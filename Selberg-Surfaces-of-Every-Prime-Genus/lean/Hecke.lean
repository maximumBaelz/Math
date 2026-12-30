import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
set_option autoImplicit false
noncomputable section
open Real Set Filter Topology
namespace Fill

open UpperHalfPlane Matrix
open scoped MatrixGroups Laplacian ContDiff

/-- One vector for all good primes, without a finiteness condition on the index. -/
theorem simultaneous {I V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Nontrivial V] (T : I → Module.End ℂ V)
    (comm : ∀ i j, Commute (T i) (T j)) :
    ∃ v : V, v ≠ 0 ∧ ∀ i, ∃ c : ℂ, T i v = c • v := by
  classical
  let P (n : ℕ) := ∃ W : Submodule ℂ V, Module.finrank ℂ W = n ∧ W ≠ ⊥ ∧
    ∀ i, ∀ x ∈ W, T i x ∈ W
  have hex : ∃ n, P n := ⟨_,⊤,rfl,top_ne_bot,fun _ _ _ => Submodule.mem_top⟩
  obtain ⟨W,hd,hw,stab⟩ := Nat.find_spec hex
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hw
  obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hw
  refine ⟨x,hne,fun i => ?_⟩
  let A : Module.End ℂ W := (T i).restrict (stab i)
  obtain ⟨c,hc⟩ := A.exists_eigenvalue
  obtain ⟨y,hy,hn⟩ := hc.exists_hasEigenvector
  have eq : T i (y:V) = c • (y:V) :=
    congrArg (fun w : W => (w:V)) (Module.End.mem_eigenspace_iff.mp hy)
  let U := W ⊓ (T i).eigenspace c
  have hu : U ≠ ⊥ := by
    have h : (y:V) ∈ U := ⟨y.property,Module.End.mem_eigenspace_iff.mpr eq⟩
    intro e
    rw [e] at h
    exact hn (Subtype.ext (show (y:V) = 0 from h))
  have st (j : I) (z : V) (hz : z ∈ U) : T j z ∈ U := by
    refine ⟨stab j z hz.1, Module.End.mem_eigenspace_iff.mpr ?_⟩
    rw [← Module.End.mul_apply, (comm i j).eq, Module.End.mul_apply,
      Module.End.mem_eigenspace_iff.mp hz.2, map_smul]
  have e : U = W := by
    by_contra hne'
    have lt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_left hne')
    rw [hd] at lt
    exact (Nat.find_min' hex (show P (Module.finrank ℂ U) from ⟨U,rfl,hu,st⟩)).not_gt lt
  have hxu : x ∈ U := by rwa [e]
  exact ⟨c,Module.End.mem_eigenspace_iff.mp hxu.2⟩

abbrev Form := ℂ → ℂ
def point (x y : ℝ) (hy : 0 < y) : ℍ := ⟨⟨x,y⟩,hy⟩

def Cusp {M : ℕ} (χ : DirichletCharacter ℂ M) (f : Form) (μ : ℝ) : Prop :=
  ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im} ∧
  (∃ z : ℍ, f z ≠ 0) ∧
  (∀ z : ℍ, -((z.im:ℂ)^2) * (Δ f) z = (μ:ℂ) * f z) ∧
  (∀ g : SL(2, ℤ), (M:ℤ) ∣ g 1 0 → ∀ z : ℍ,
    f (g • z : ℍ) = χ ((g 1 1 : ℤ) : ZMod M) * f z) ∧
  (∃ C : ℝ, ∀ z : ℍ, ‖f z‖ ≤ C) ∧
  ∀ (g : SL(2, ℤ)) (y : ℝ) (hy : 0 < y),
    (∫ x in (0:ℝ)..(M:ℝ), f (g • point x y hy : ℍ)) = 0

abbrev Good (M : ℕ) := {l : ℕ // l.Prime ∧ ¬ l ∣ M}

def op {M : ℕ} (χ : DirichletCharacter ℂ M) (l : Good M) (f : Form) (z : ℍ) : ℂ :=
  (Real.sqrt (l.val:ℝ) : ℂ)⁻¹ *
    (χ (l.val : ZMod M) * f ((l.val:ℂ)*z) +
     ∑ b ∈ Finset.range l.val, f (((z:ℂ)+b) / l.val))

def InputS : Prop :=
  ∀ (M : ℕ) (χ : DirichletCharacter ℂ M) (f : Form) (μ : ℝ), 0 < M →
    Cusp χ f μ → (∀ l : Good M, ∃ c : ℂ, ∀ z : ℍ, op χ l f z = c * f z) →
      ∃ t : ℝ, μ = 1/4+t^2

/-- A nonzero finite-dimensional character component at a specified eigenvalue. -/
structure Packet (M : ℕ) (μ : ℝ) where
  χ : DirichletCharacter ℂ M
  V : Type
  [grp : AddCommGroup V]
  [vec : Module ℂ V]
  [finite : FiniteDimensional ℂ V]
  [nt : Nontrivial V]
  form : V →ₗ[ℂ] Form
  cusp : ∀ x : V, x ≠ 0 → Cusp χ (form x) μ
  T : Good M → Module.End ℂ V
  comm : ∀ i j, Commute (T i) (T j)
  hecke : ∀ l x (z : ℍ), form (T l x) z = op χ l (form x) z

theorem packet_bound {M : ℕ} {μ : ℝ} (hm : 0 < M) (s : InputS) (p : Packet M μ) :
    1/4 ≤ μ := by
  let := p.grp
  let := p.vec
  let := p.finite
  let := p.nt
  obtain ⟨v,hv,e⟩ := simultaneous p.T p.comm
  have eq (l : Good M) : ∃ c : ℂ, ∀ z : ℍ, op p.χ l (p.form v) z = c*p.form v z := by
    obtain ⟨c,hc⟩ := e l
    refine ⟨c,fun z => ?_⟩
    rw [← p.hecke, hc, map_smul]
    rfl
  obtain ⟨t,ht⟩ := s M p.χ (p.form v) μ hm (p.cusp v hv) eq
  linarith [sq_nonneg t]

/-- Classical transfer: an exceptional gap gives a nonzero cuspidal
character component at level N². This does not assume Hecke eigenvectors. -/
def Transfer (N : ℕ) (gap : ℝ) : Prop := gap < 1/4 → Nonempty (Packet (N^2) gap)

theorem gap_lower {N : ℕ} {gap : ℝ} (hn : 7 ≤ N) (s : InputS) (tr : Transfer N gap) :
    1/4 ≤ gap := by
  by_contra! he
  have hn0 : 0 < N := by omega
  obtain ⟨p⟩ := tr he
  exact he.not_ge (packet_bound (by positivity) s p)

end Fill

