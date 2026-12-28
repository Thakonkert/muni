# RFC 0009: Fallbacks that fit the situation

Status: accepted, implemented after version 0.3.1

## Problem

A fallback has to be safe in every allowed situation, and it is always the same reflex. Some systems have no such reflex, although they always have *something* safe to do.

Take a room with a heat pump. Its compressor has to rest for ten minutes before it changes from cooling to heating.

- Heating is right when it is cold, and wrong when it is warm.
- Doing nothing is right in the middle, and wrong near the limits.
- Moving toward the middle, as [`keep_warm`](../spec/standard-library.md) does, keeps the temperature safe. But it can turn from heating to cooling in the next tick, so the rest of the compressor cannot be promised.

The second problem shows when an assumption of the proof turns out to be wrong. Somebody opens a window in winter. The agent notices and takes the fallback, which is one compromise for all situations. It heats a little, when it should heat as much as it can.

## Proposal

A `fallback` can name several reflexes in an order:

```muni
fallback heat else cool else wait
```

Each of them says with `requires` when it is right. The first one that is allowed runs.

```muni
reflex heat
  requires room.temperature <= 20degC and since.cooling >= 10min
{
  room.temperature += 1degC
  since.heating = 0min
  since.cooling += tick
}
reflex cool
  requires room.temperature >= 24degC and since.heating >= 10min
{
  room.temperature -= 1degC
  since.heating += tick
  since.cooling = 0min
}
reflex wait
  requires room.temperature >= 18.5degC and room.temperature <= 25.5degC
{
  since.heating += tick
  since.cooling += tick
}
```

### What is proved

One claim is new: **in every allowed situation, at least one of them is allowed.** If that is not so, the compiler shows a situation in which none is:

```text
error: there are situations in which no fallback is allowed
   = counterexample: room.temperature = 18.25degC, since.heating = 0s, since.cooling = 0s
   = help: name another reflex that is allowed then, as in `fallback heat else cool else wait`, or add an invariant that excludes this
```

The second kind of help matters. Here it leads to something that the author has to know anyway: while the compressor rests, the room must be far enough from the limit that it may have to turn to.

```muni
invariant rested {
  assert since.heating >= 0min
  assert since.cooling >= 0min
  assert room.temperature >= 20degC when since.cooling < 5min
  assert room.temperature >= 19degC when since.cooling < 10min
  assert room.temperature <= 24degC when since.heating < 5min
  assert room.temperature <= 25degC when since.heating < 10min
}
```

A fallback without `requires` is always allowed, so nothing changes for programs that have one. A single reflex with `requires` becomes possible as well, if it can be proved that it is always allowed.

### When an assumption was broken

Then the proof promises nothing, and the order still decides:

1. The first reflex whose `requires` is true runs.
2. A condition about a quantity without a usable reading counts as false. A reading is not usable if it is missing or outside of its range. One that only moved faster than its `drift` is used, because it is the best that is known.
3. If none is allowed, the last one runs.

So the last place belongs to what is best when nothing is known.

### Together with other features

- **Several `fallback` lines** still run together, so that every part can bring its own. Each line picks for itself. A reflex of one line cannot change a quantity that any reflex of another line changes, and every combination is proved. There can be up to 100 of them.
- **Guards** are not added to the reflexes of a fallback, as before.
- **Teams** need nothing new. Each member always has an allowed fallback of its own.
- **Rules** can still suggest each of the reflexes.
- **A warning** says when a reflex can never have its turn, because an earlier one is always allowed. A reflex that only fits situations outside of the invariants gets no warning, because it can be meant for broken assumptions.

`else` only has a meaning after the name of a reflex in a `fallback`. It is not reserved, so existing names stay valid.

## Why this is safe

The proof is still an induction over ticks. Every reflex is already proved like an action: if its `requires` is true, the invariants hold afterwards. Until now the fallback ran without a check because it had no `requires`. Now the new claim guarantees that there is always one whose `requires` is true, and the runtime runs only that one.

The claim is a statement of linear arithmetic like the others: the invariants and ranges, together with the opposite of each `requires`, contradict each other. The kernel checks it, and the kernel does not change.

Two pieces of trusted code are new: how the claim is written down, and how the runtime picks. Both get tests and [planted mistakes](../planted/), such as a runtime that takes the last reflex too early.

Outside of the assumptions nothing was promised before and nothing is promised now.

## What was tried

This was measured with a prototype, before the RFC was accepted. A complete program is in [`examples/heat_pump.muni`](../examples/heat_pump.muni).

- The room above is proved in 3 milliseconds. Without `else wait`, or without the invariants about the rest, it is rejected.
- We ran a larger version of the room, with ventilation as a second agent, in a simulator with 20 times two days per situation. Its assumptions were broken on purpose, and we counted the five-minute steps with a temperature below 18 degrees or a compressor that did not rest.

| Out of 11,520 steps | One fallback | Heating in order, ventilation as before | Both in order |
| :--- | :--- | :--- | :--- |
| A window is open in winter | 757 | 0 | 0 |
| The heater has 30% of its power | 0 | 146 | 0 |
| 25 people instead of 12 | 93 | 0 | 0 |

The middle column is a warning: a better fallback for one agent can be worse for all. The room heated as much as it could, the weak heater never reached what the proof expects, and so the ventilation stayed at its own fallback, which is full power, and let the cold in. An order such as "a little air if the air is good, else all of it" solved that. The program in the last column was written after seeing the middle one.

## Alternatives

- **A block with conditions**, as in `fallback { when ... { heat } otherwise { wait } }`. It repeats the conditions that `requires` states already, and the two could differ.
- **Expressions with cases**, such as `max(...)` or `if` in an effect. One reflex could then do everything, but it would be harder to read and every use would double the cases of a proof.
- **Any allowed reflex, without an order.** The proof would be the same, but nobody could tell what happens, and there would be no answer for broken assumptions.
- **Checking only while running** that one is allowed. Then the author learns about the gap from the robot instead of the compiler.
- **A fallback for each kind of trouble**, such as `on missing room.temperature`. It is more precise, and could be added later. It does not replace the order, because the right answer also depends on the situation when nothing is wrong.

## Open questions

- **Should a condition be able to ask whether a reading is missing?** In a team, one member can have no reading while another one has all of its own. The other one takes its fallback too, but cannot tell why. In the simulator this meant that the ventilation kept to a little air while the thermometer was silent, although the room was supposed to get all the air it can in that case.
- **Should `keep_warm` and `keep_level` use an order?** Their promises are about any effort, so this would be a new part rather than a change.
- **Should the record of a tick say why a fallback ran**, for people who look for the cause later?
