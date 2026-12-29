import Interface
import Mathlib.Algebra.Field.ZMod
set_option autoImplicit false
noncomputable section
namespace Selberg
open UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups Laplacian ContDiff
namespace NewTrace

variable {q r : ℕ} {a b : ℤ} {f u : TestFn} {μ : ℝ}

abbrev Modular := SL(2, ℤ)

/-- One representative per left coset of Γ₀(qr) in Γ₀(r). -/
def Representatives (q r : ℕ) (s : Option (Fin q) → Modular) : Prop :=
  (∀ i, s i ∈ Gamma0 r) ∧
    ∀ g ∈ Gamma0 r, ∃! i, g * (s i)⁻¹ ∈ Gamma0 (q*r)

/-- The ordinary degeneracy trace vanishes, with no normalization choice. -/
def Kernel (q r : ℕ) (v : ℍ → ℂ) : Prop :=
  ∀ s : Option (Fin q) → Modular, Representatives q r s →
    ∀ z : ℍ, ∑ i, v (s i • z) = 0

def rep (h : (q:ℤ)*a - (r:ℤ)*b = 1) : Option (Fin q) → Modular
  | none => 1
  | some i => ⟨!![a, a*(i.val:ℤ)+b; (r:ℤ), (r:ℤ)*(i.val:ℤ)+q], by
      simp [det_fin_two]
      linear_combination h⟩

theorem lower (g u : Modular) :
    (g*u⁻¹) 1 0 = g 1 0 * u 1 1 - g 1 1 * u 1 0 := by
  simp [adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg]

theorem two_places (h : (q:ℤ)*a - (r:ℤ)*b = 1) {g : Modular}
    (hg : g ∈ Gamma0 r) : g ∈ Gamma0 (q*r) ↔ (g 1 0 : ZMod q) = 0 := by
  rw [Gamma0_mem,ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_mul,
    ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hc : IsCoprime (q:ℤ) r := ⟨a,-b,by linear_combination h⟩
  exact ⟨fun hn => (dvd_mul_right _ _).trans hn,fun hn =>
    hc.mul_dvd hn ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hg)⟩

theorem rep_mem (h : (q:ℤ)*a - (r:ℤ)*b = 1) (i : Option (Fin q)) :
    rep h i ∈ Gamma0 r := by
  cases i with
  | none => exact (Gamma0 r).one_mem
  | some i => rw [Gamma0_mem]; simp [rep]

theorem representatives (hq : q.Prime) (h : (q:ℤ)*a - (r:ℤ)*b = 1) :
    Representatives q r (rep h) := by
  let _ : Fact q.Prime := ⟨hq⟩
  refine ⟨rep_mem h, ?_⟩
  intro g hg
  have crit (i : Option (Fin q)) := two_places h ((Gamma0 r).mul_mem hg
    ((Gamma0 r).inv_mem (rep_mem h i)))
  have atInf : g * (rep h none)⁻¹ ∈ Gamma0 (q*r) ↔ (g 1 0 : ZMod q) = 0 := by
    simpa [rep] using crit none
  have hr : (r : ZMod q) ≠ 0 := by
    have eq := congrArg (fun t : ℤ => (t:ZMod q)) h
    intro he
    simp [he] at eq
  have atI (i : Fin q) : g * (rep h (some i))⁻¹ ∈ Gamma0 (q*r) ↔
      (g 1 0 : ZMod q) * i.val = g 1 1 := by
    rw [crit,lower]
    have hh : (g 1 0:ZMod q)*(r*(i.val:ZMod q)) - (g 1 1:ZMod q)*r =
        ((g 1 0:ZMod q)*i.val - g 1 1)*r := by ring
    simp [rep,hh,hr,sub_eq_zero]
  by_cases he : (g 1 0 : ZMod q) = 0
  · refine ⟨none,atInf.mpr he,?_⟩
    rintro (_|i) hi
    · rfl
    have hd := (atI i).mp hi
    rw [he,zero_mul] at hd
    have det := g.det_coe
    rw [det_fin_two] at det
    have dd := congrArg (fun t : ℤ => (t:ZMod q)) det
    simp [he,← hd] at dd
  · let t := (g 1 1 : ZMod q)/(g 1 0 : ZMod q)
    let i : Fin q := ⟨t.val,t.val_lt⟩
    have hi : (g 1 0 : ZMod q)*i.val = g 1 1 := by
      change (g 1 0 : ZMod q)*t.val = g 1 1
      rw [ZMod.natCast_zmod_val]
      exact mul_div_cancel₀ _ he
    refine ⟨some i,(atI i).mpr hi,?_⟩
    rintro (_|j) hj
    · exact (he (atInf.mp hj)).elim
    have eq := mul_left_cancel₀ he (((atI j).mp hj).trans hi.symm)
    have hv := congrArg ZMod.val eq
    rw [ZMod.val_natCast_of_lt j.isLt, ZMod.val_natCast_of_lt i.isLt] at hv
    exact congrArg some (Fin.ext hv)

end NewTrace
end Selberg

