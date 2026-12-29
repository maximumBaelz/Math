import Lake
open Lake DSL

package alwz

require "leanprover-community" / "mathlib" from git
  "https://github.com/leanprover-community/mathlib4" @ "d13f23b723b8a846827a245b89c10fc7d3f11612"

@[default_target]
lean_lib ALWZ where
  leanOptions := #[⟨`autoImplicit, false⟩]

lean_lib Lemmata where
  srcDir := "upstream/lean"

lean_lib FixedPointTheorems where
  srcDir := "upstream/lean"
  leanOptions := #[⟨`autoImplicit, false⟩]

lean_lib OAI where
  srcDir := "upstream/lean"
  leanOptions := #[⟨`autoImplicit, false⟩]

lean_lib Main where
  leanOptions := #[⟨`autoImplicit, false⟩]

