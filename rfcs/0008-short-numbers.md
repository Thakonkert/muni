# RFC 0008: Short numbers

Status: accepted, implemented in version 0.3.1

## Problem

Muni calculates with exact fractions. An agent that scales a `var` in every tick, as in `x = x * 0.93`, needs two more digits each time. After 19 ticks the number does not fit any more and the agent stops. The program was proved, and its robot now has no controller.

Fading, smoothing and averaging are ordinary things to do, so this is not a rare mistake that a warning could prevent.

## Proposal

At the beginning of a tick, after the sensors were read, the runtime looks at each `var` whose denominator is above 10^12. It replaces the value by the nearest number with nine decimals below it, or else the one above it. It only does so if

- every range that was respected still is, and
- every invariant that was true still is.

Otherwise it tries the other neighbour, and after that it keeps the exact number.

In a team this happens for all members together, over the invariants of the team as well. A linked quantity stays the same number for everybody who knows it.

## Why this is safe

The proof says: from *any* state in which the ranges and invariants hold, every allowed action leads to a state in which they hold again. It never says how that state came about. The runtime moves from one such state to another one, and the proof continues from there.

The kernel and the statements it checks are the same as before. All that is new is trusted code in the runtime, and a [planted mistake](../planted/) checks that tests notice if it ignores an invariant.

What changes is the meaning of an assignment: after `x = x * 0.93` the value can differ from the exact one by less than 0.000000001 in base units, once it has become long. Programs in which numbers stay short behave exactly as before, and the others used to stop. That is why this does not need a new second number in the sense of [RFC 0004](0004-versions-and-compatibility.md).

## Alternatives

- **A warning** would leave the agent just as unable to run.
- **Numbers of any length** never stop, but get slower with every tick, without limit.
- **Floating point** rounds everywhere and at every step. Then the numbers at run time are never those of the proof.
- **Rounding in the proof**, as an error that is added to each assignment, is honest as well. It would make proofs fail that have no room to spare, and every program would pay for something that few need.

## Limits

- An agent still stops when a number is too large, as in `n = n * 2` without a range.
- An invariant that is an equation between a `var` and something else can make both neighbours false. Then the number stays exact, and the agent can still stop.
