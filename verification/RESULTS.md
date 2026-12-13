# Verification record

## Formal theorem

Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The supplied sources, replay drivers and dependency transcript match those used in a fresh extraction with no project build artifacts. Kernel replay used the same pinned local Mathlib dependencies, not a newly downloaded cache.

- `bash verification/replay.sh --local`: exit 0; 44.88 s, peak reported RSS 1,068,532 KiB. Project compilation was sequential, with warnings treated as errors.
- 16 Lean modules, 2,790 lines. The 69 reports match [axioms.txt](axioms.txt): 64 use the three standard axioms, three use only `propext` and `Quot.sound`, two use no axioms.
- The exact final line is:

```text
'SupportedSwap.Mark.problem524' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The theorem uses classical choices. It proves existence of an equivalence for the original full-union problem, not that any particular executable matching is returned. See [the statement audit](../AUDIT.md).

## Exact computation

`bash verification/test.sh`: exit 0; 25.14 s, peak reported RSS 26,176 KiB. The checks use integers and rational numbers; the logs are expected program outputs, not environment or build logs. Timings are observations, not complexity bounds.

| Alphabet size | All supported pairs | Full union |
| ---: | ---: | ---: |
| 0 | 1 | 1 |
| 1 | 4 | 3 |
| 2 | 25 | 18 |
| 3 | 256 | 192 |
| 4 | 4,225 | 3,336 |
| 5 | 106,276 | 87,480 |
| **Total** | **110,787** | **91,030** |

[Direct checks](verify.py) and the [five-letter run](verify5.py) test the product, union, exact intersection, both declared cycle partitions and inverse recovery. Five-letter image sets are also checked by partition pair. Additional six-letter cases do not count toward the table.

- [Elimination](jucys.py): every reduced column through six letters, with rational elimination and integer recomposition. [Transcript](cert.log)
- [Crossings](crossing.py): 5,906 nonidentity permutations through seven letters, with cancelling pairs deliberately inserted as an extra check that the word need not be reduced. [Transcript](crossing.log)
- [Separate checker](../review.py): 221,928 local switch checks with unspecialized exponent vectors, all reduced columns through six letters, and 5,546 forward/inverse checks (4,409 full union). The checker evaluates the reference map, but recomputes products, declared types and coefficient columns independently. The inverse pass clears the matching and copy caches. These tests overlap the table and are not added to it. [Transcript](../review.log)
- [Worked example](example.py): a separate replay follows both four-letter copies through the paper's switches and checks the limitation of the earlier one-type map on three letters. [Transcript](example.log)

All numerical tests are finite. The unrestricted argument is in the paper and formal theorem, not an extrapolation from these counts.
