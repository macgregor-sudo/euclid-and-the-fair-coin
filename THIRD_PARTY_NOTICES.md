# Software and sources

The original Lean code is available under [Apache-2.0](LICENSE) to the extent of the contributors’ rights. The licence covers the Lean sources and does not specify terms for the paper.

## Lean and Mathlib

The [toolchain](lean-toolchain) selects [Lean 4.36.0](https://github.com/leanprover/lean4/tree/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9). The project imports Mathlib. The eight further entries in the [Lake manifest](lake-manifest.json) belong to Mathlib’s dependency graph. Each package retains its own notices in its checkout.

| Library | Revision | Licence |
|---|---|---|
| mathlib | [`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) | [Apache-2.0](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/LICENSE) |
| plausible | [`054b228ce0ac61d767c6e71ba73a24728f191b72`](https://github.com/leanprover-community/plausible/tree/054b228ce0ac61d767c6e71ba73a24728f191b72) | [Apache-2.0](https://github.com/leanprover-community/plausible/blob/054b228ce0ac61d767c6e71ba73a24728f191b72/LICENSE) |
| LeanSearchClient | [`4fb58e749ef3fc0395fe274f6cab70c2ea85f1c9`](https://github.com/leanprover-community/LeanSearchClient/tree/4fb58e749ef3fc0395fe274f6cab70c2ea85f1c9) | [Apache-2.0](https://github.com/leanprover-community/LeanSearchClient/blob/4fb58e749ef3fc0395fe274f6cab70c2ea85f1c9/LICENSE) |
| importGraph | [`8370c640afcd1cc3fb1cb9bf1560cc66eafee5e0`](https://github.com/leanprover-community/import-graph/tree/8370c640afcd1cc3fb1cb9bf1560cc66eafee5e0) | [Apache-2.0](https://github.com/leanprover-community/import-graph/blob/8370c640afcd1cc3fb1cb9bf1560cc66eafee5e0/LICENSE) |
| proofwidgets | [`2f0f3520daeac2d9310ff25b7a877a0e5cdaa203`](https://github.com/leanprover-community/ProofWidgets4/tree/2f0f3520daeac2d9310ff25b7a877a0e5cdaa203) | [Apache-2.0](https://github.com/leanprover-community/ProofWidgets4/blob/2f0f3520daeac2d9310ff25b7a877a0e5cdaa203/LICENSE) |
| aesop | [`66ff77cf0c4c898799e4b94d14db55f7a02d0c5a`](https://github.com/leanprover-community/aesop/tree/66ff77cf0c4c898799e4b94d14db55f7a02d0c5a) | [Apache-2.0](https://github.com/leanprover-community/aesop/blob/66ff77cf0c4c898799e4b94d14db55f7a02d0c5a/LICENSE) |
| Qq | [`ff055a2fcc835935e0ae607339b455a5f5896b4b`](https://github.com/leanprover-community/quote4/tree/ff055a2fcc835935e0ae607339b455a5f5896b4b) | [Apache-2.0](https://github.com/leanprover-community/quote4/blob/ff055a2fcc835935e0ae607339b455a5f5896b4b/LICENSE) |
| batteries | [`b4b25a3886a16daacaf6615c2eea7170a6e8f458`](https://github.com/leanprover-community/batteries/tree/b4b25a3886a16daacaf6615c2eea7170a6e8f458) | [Apache-2.0](https://github.com/leanprover-community/batteries/blob/b4b25a3886a16daacaf6615c2eea7170a6e8f458/LICENSE) |
| Cli | [`50810f72af7618bee62fe9800dc26e806c188703`](https://github.com/leanprover/lean4-cli/tree/50810f72af7618bee62fe9800dc26e806c188703) | [MIT](https://github.com/leanprover/lean4-cli/blob/50810f72af7618bee62fe9800dc26e806c188703/LICENSE) |

The HTML template and JavaScript in [importGraph](https://github.com/leanprover-community/import-graph/tree/8370c640afcd1cc3fb1cb9bf1560cc66eafee5e0/html-template) have separate MIT notices in that checkout. The project does not vendor these dependencies.

## Mathematical sources and earlier work

The [README](README.md) and [formalization metadata](formalization.yaml) identify the mathematical sources. The earlier packages of the author are cited for context. No Lean files from those packages are part of this dependency graph.

Lean verification status for version 1.0.1 is given in the [README](README.md#lean-verification-and-licence).

Except for attributed third-party material, all text and code is AI-generated under Robert MacGregor’s direction.
