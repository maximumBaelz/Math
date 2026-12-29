import Coordinates
import CuspTransfer
import Mathlib.NumberTheory.Modular
set_option autoImplicit false
noncomputable section
open Real Set Filter Topology
namespace Fill


open UpperHalfPlane Matrix
open scoped MatrixGroups
namespace Rows

abbrev Row := ℤ × ℤ
def encode : I → Row := Sum.elim (fun _ => (0,1)) (fun i => (↑i.1+1,i.2))
def both : I ⊕ I → Row := Sum.elim encode (fun i => -encode i)

theorem both_inj : Function.Injective both := by
  rintro ((⟨⟩|⟨n,d⟩)|(⟨⟩|⟨n,d⟩)) ((⟨⟩|⟨m,e⟩)|(⟨⟩|⟨m,e⟩))
    <;> simp [both,encode] <;> omega

theorem hits {v : Row} (h : IsCoprime v.1 v.2) : v ∈ range both := by
  obtain ⟨c,d⟩ := v
  change IsCoprime c d at h
  rcases lt_trichotomy c 0 with h'|rfl|h'
  · refine ⟨Sum.inr (Sum.inr ((-c-1).toNat,-d)),?_⟩
    simp [both,encode]
    omega
  · have hd : d.natAbs = 1 := by simpa [Int.gcd] using Int.isCoprime_iff_gcd_eq_one.mp h
    rcases (show d = 1 ∨ d = -1 by omega) with rfl|rfl
    · exact ⟨Sum.inl (Sum.inl ()),rfl⟩
    · exact ⟨Sum.inr (Sum.inl ()),rfl⟩
  · refine ⟨Sum.inl (Sum.inr ((c-1).toNat,d)),?_⟩
    simp [both,encode]
    omega

open scoped Classical in
def total (z : ℍ) (v : Row) : ℝ :=
  if IsCoprime v.1 v.2 then
    z.im^2 / Complex.normSq ((v.1:ℂ)*z+(v.2:ℂ))^2 else 0

theorem parity (z : ℍ) (v : Row) : total z (-v) = total z v := by
  simp only [total,Prod.fst_neg,Prod.snd_neg,Int.cast_neg,neg_mul,← neg_add,
    Complex.normSq_neg,Int.isCoprime_iff_gcd_eq_one,Int.gcd,Int.natAbs_neg]

theorem on_encode (z : ℍ) (i : I) : total z (encode i) = term z.re z.im i := by
  rcases i with _|⟨n,d⟩
  · simp [total,encode,term,Int.isCoprime_iff_gcd_eq_one,Int.gcd]
  · have co : IsCoprime ((n:ℤ)+1) d ↔ Nat.Coprime (n+1) d.natAbs := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      change _ = _ ↔ Nat.gcd _ _ = _
      rw [← Nat.cast_add_one]
      rfl
    simp only [total,encode,term,Sum.elim_inr,weight, co]
    split
    · simp [Complex.normSq_apply,pow_two]
    · rfl

def E (z : ℍ) := (∑' v, total z v) / 2

theorem represented (z : ℍ) (hy : 1/2 ≤ z.im) : E z = series z.re z.im := by
  have zero : ∀ v ∉ range both, total z v = 0 := by
    intro v hv
    simp [total,show ¬ IsCoprime v.1 v.2 from fun h => hv (hits h)]
  have hi : HasSum (total z) (eisenstein z.re z.im + eisenstein z.re z.im) := by
    apply (both_inj.hasSum_iff zero).mp
    apply HasSum.sum
    · simpa only [Function.comp_def,both,Sum.elim_inl,on_encode] using
        (sum_all z.re hy)
    · simpa only [Function.comp_def,both,Sum.elim_inr,parity,on_encode] using
        (sum_all z.re hy)
  rw [E,hi.tsum_eq,series_eq z.re hy]
  ring

end Rows
end Fill

