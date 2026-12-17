# Verification on 17 December 2026

Lean 4.31.0 elaborated the 7 proof modules in `SampledClock/`. Each compiled module passed a separate `leanchecker --verbose` replay. The import file [`SampledClock.lean`](SampledClock.lean) was then compiled against those same modules and passed its own replay. The check used prebuilt dependencies with Mathlib at `fabf563a7c95a166b8d7b6efca11c8b4dc9d911f`.

[`CheckAxioms.lean`](CheckAxioms.lean) printed the dependencies of 66 selected declarations. The only axioms reported were `propext`, `Classical.choice` and `Quot.sound`.

See the [statement guide](SCOPE.md) for the hypotheses and the arguments that remain outside Lean. The [replay instructions](REPLAY.md) give the Lake commands for a fresh checkout.

## SHA-256 of the release inputs

```text
bc5ce872dd37d33dede4978a3e80680ba9972d2cdbf98b8af9e47363450ec28b  CheckAxioms.lean
2a6ee531fd2a2666804b3d2aa02fabe0c3c303272373385aacc1d13236d8fff1  SampledClock.lean
161764ddabf8cc03c970701ee5ba4aac3f57e16647e5e3091ee928ef8f491ca4  SampledClock/AliasDepth.lean
37f3e4cb0b257714b9657501f377016d6fdb89887218979fc169dd21b89dcb8d  SampledClock/Basic.lean
359c0ea29eac7fb9acdc5708a88c75649584a95110065fed375e9703d5bac874  SampledClock/EhrenfestModel.lean
1ade434cc460635bb77e82689a95897fdd476a7bcb53844e1ff38a04bccc8562  SampledClock/EhrenfestMoments.lean
00d3a24daf734938f5fedb6306ed2461347357cc2b2a4e86051c7aeec7f334cf  SampledClock/FiniteResidual.lean
94ed3326b08b4766404393f191ce7ca137a8745b5262015445abd33cd03c8ef4  SampledClock/GaussianEnvelope.lean
7e1c4e16479aef52114f77192932d892dea796f6e32d8857ad73e06088e64ded  SampledClock/HoldingTime.lean
7f03e3a7d882345d046894f59f24420de7c58a9d146d109dfd41c7833ad4ea32  lakefile.toml
efac0b94923b2d8b6840cd35be9177ad0fc5ab2332f4f4311c98712cee92fdee  lean-toolchain
```
