import LiePowerC
import LieGeneralB
import LieCocharA
set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section
open CategoryTheory AlgebraicGeometry MonObj MainClauses.AbelianCuspForms
open scoped Classical
namespace NumberFieldES.Lie
variable {K : Type} [Field K] {P : Pair K ℂ} {A : AbelianVariety K} {N r : ℕ}
    {D : Type} [DivisionRing D] [Algebra P.E D] (M : RationalModel P D)

namespace RationalModel
theorem zero (f : EndZ P) (hf : f.val = 1) : M.emb f = 0 := by
  have h := M.add f f f (by rw [hf, _root_.one_mul])
  exact (add_left_cancel ((add_zero _).trans h)).symm

theorem on_prod [IsCommMonObj P.A.X] (s : Finset (Fin r)) (u : Fin r → EndZ P)
    (h : EndZ P) (hh : h.val = ∏ j ∈ s, (u j).val) :
    M.emb h = ∑ j ∈ s, M.emb (u j) := by
  induction s using Finset.induction_on generalizing h with
  | empty =>
    rw [Finset.prod_empty] at hh
    rw [Finset.sum_empty, M.zero h hh]
  | @insert i t hi ih =>
    let f : EndZ P := ⟨∏ j ∈ t, (u j).val, Power.mon_prod _ _ fun j => (u j).property⟩
    rw [Finset.prod_insert hi] at hh
    rw [Finset.sum_insert hi, M.add (u i) f h hh, ih f rfl]

theorem multiplied (h : P.A.EndRank N) (f : EndZ P) (m : ℕ) :
    ∃ g : EndZ P, M.emb g = m • M.emb f := by
  obtain ⟨I⟩ := Lattice.ofRank h
  let p := (RawAction.original M).onRing I
  refine ⟨I.equiv (m • I.equiv.symm f), ?_⟩
  change p (m • I.equiv.symm f) = _
  rw [map_nsmul]
  exact congrArg (m • ·) (congrArg M.emb (I.equiv.apply_symm_apply f))

theorem common (h : P.A.EndRank N) {J : Type} [Fintype J] (x : J → D) :
    ∃ (m : ℕ) (u : J → EndZ P), m ≠ 0 ∧ ∀ j, M.emb (u j) = m • x j := by
  choose n f hn hf using fun j => M.den (x j)
  let m := ∏ j, n j
  have hm : m ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hn i)
  have hu (i : J) : ∃ g, M.emb g = m • x i := by
    let k := ∏ j ∈ Finset.univ.erase i, n j
    obtain ⟨g, hg⟩ := M.multiplied h (f i) k
    have hk : k * n i = m := Finset.prod_erase_mul _ _ (Finset.mem_univ i)
    exact ⟨g, by rw [hg, hf, ← mul_smul, hk]⟩
  choose u hu using hu
  exact ⟨m, u, hm, hu⟩
end RationalModel
end NumberFieldES.Lie
#print axioms NumberFieldES.Lie.RationalModel.common