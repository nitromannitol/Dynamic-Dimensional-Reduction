import Lake
open Lake DSL

package «dynamic-dimensional-reduction» where
  leanOptions := #[⟨`autoImplicit, false⟩]

require «lattice-probability» from git
  "https://github.com/nitromannitol/Lattice-Probability.git" @ "4813e841be22ce80bb1ad2d24ba606a63eb98b8a"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "065356127b1dc0016f66b7283ce0ce2c4055aa55"

/-- The comparator audit surfaces (`DimRedAudit/*/Challenge.lean`,
`DimRedAudit/*/SolutionBasic.lean`, `DimRedAudit/*/Solution.lean` and
`DimRedAudit/Support/`).  Deliberately **not** a default target: it builds only on demand
(`lake build DimRedAudit`), so the ordinary project build is unchanged. -/
lean_lib «DimRedAudit» where
  globs := #[.submodules `DimRedAudit]
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩,
    ⟨`linter.unusedVariables, true⟩,
    ⟨`linter.unusedSectionVars, true⟩,
    ⟨`linter.unusedSimpArgs, true⟩,
    ⟨`linter.unnecessarySimpa, true⟩,
    ⟨`linter.deprecated, true⟩
  ]

@[default_target]
lean_lib «DimRed» where
  globs := #[.andSubmodules `DimRed]
