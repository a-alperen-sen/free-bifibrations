import Lake
open Lake DSL

package bifibration where
  leanOptions := #[⟨`autoImplicit, false⟩]

@[default_target]
lean_lib Bifibration where
  srcDir := "."
