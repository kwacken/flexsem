# flexsem

Small-step monadic semantics for effectful or graded monadic languages in
Lean 4. Effect or grade soundness is by construction by stepping into
flexibly-graded trees.

The examples at the end of `EffectSystem.lean` print the trees with `#reduce`.

| File                            | Contents                                                        |
|---------------------------------|-----------------------------------------------------------------|
| `Flexsem/Context.lean`          | Contexts, de Bruijn variables, renaming and substitution        |
| `Flexsem/Algebra.lean`          | Partially ordered monoids, categories enriched in partial orders |
| `Flexsem/MonadicPCF.lean`       | Monadic PCF, with trees in a free monad                         |
| `Flexsem/GrMonadicPCF.lean`     | PCF with a monad graded by a partially ordered monoid           |
| `Flexsem/TGrMonadicPCF.lean`    | PCF with a category-graded monad                                |
| `Flexsem/TPCGrMonadicPCF.lean`  | The same, with quantifiers over grades and grade equations      |
| `Flexsem/EffectSystem.lean`     | A λ-calculus with booleans, with a type-and-effect system |

