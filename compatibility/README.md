# Compatibility

The programs of every released version, and what they did. They are tested with every change, so that a program that was accepted once keeps being accepted and keeps doing the same, as [RFC 0004](../rfcs/0004-versions-and-compatibility.md) promises.

| Folder | Contents |
| :--- | :--- |
| `0.3.0`, `0.3.1`, ... | The [examples](../examples) as they were in that version, never changed afterwards |
| `every_part.muni`, `every_unit.muni`, `every_state.muni` | Everything in the standard library, all units and all intent states that a program can name |
| `*.run` | What each agent was told in 80 ticks, some of it missing, and what the code of **that version** did |

In a line of a `.run` file, the readings come first. After the arrow there are the variables in brackets, and then the action.

If a test here fails, the change breaks programs of others. Usually the change is what has to be fixed. The exceptions are in RFC 0004: a program that was accepted by mistake may be rejected. Then the change log says so, and the program gets a comment here instead of being removed.

## Adding a version

This belongs to every release. For 0.4.0, with the code of that version:

```bash
mkdir compatibility/0.4.0
```

```bash
cp examples/*.muni compatibility/0.4.0/
```

```bash
MUNI_RECORD=0.4.0 cargo test -p muni-runtime --test compatibility
```

Add an `every_...` program if the version brought new parts, units or states.
