import SystoleMinimum
import AOrder

/-!
# The integral trace threshold for the systole

After excluding |tr| ≤ T the integer trace is at least T+1 in absolute
value. The displacement inequality therefore yields the exact stated
lower bound without requiring a formula for a translation axis.
-/

set_option autoImplicit false
noncomputable section
open UpperHalfPlane Matrix Real
open scoped unitInterval ENNReal MatrixGroups
namespace Selberg

def traceLength (T : ℕ) := 2 * Real.arcosh (((T : ℝ)+1)/2)

variable {Q : Family} {p T : ℕ} {Γ : Lattice}

lemma nonscalar_integral_trace (tr : TraceInput Q) (faith : FaithfulSecond Q)
    [Fact p.Prime] (hΓ : Q 13 p Γ) (g : Γ) (z : ℍ) (hne : g • z ≠ z) :
    ∃ t : ℤ, (SpecialLinearGroup.mapGL ℝ g.val).val.trace = t ∧
      Nonempty (LocalUnit p t) ∧ 2 < |t| := by
  let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
  obtain ⟨t,ht,w,hw⟩ := faith 13 p Γ hΓ g.val g.property z hne
  have ht2 : 2 < |t| := by
    rcases lt_trichotomy |t| 2 with lt | eq | gt
    · obtain ⟨s,hs,⟨v⟩⟩ := tr 13 p Γ hΓ g.val g.property
      have hst : s = t := by exact_mod_cast hs.symm.trans ht
      subst s
      exact (no_small_trace (Or.inl rfl) (abs_lt.mp lt).1 (abs_lt.mp lt).2 v).elim
    · let := w.div
      let := w.alg
      have hsq : t^2 = 4 := by nlinarith [sq_abs t]
      have hsq' : (t : ℚ_[p])^2 = 4 := by exact_mod_cast hsq
      have hr : ((t : ℚ_[p])/2)^2 - t*((t : ℚ_[p])/2) + 1 = 0 := by
        linear_combination -hsq'/4
      obtain ⟨x,hx⟩ := scalar_of_split w.u (t : ℚ_[p]) _ hr w.characteristic
      exact (hw x hx).elim
    · exact gt
  exact ⟨t,ht,⟨w⟩,ht2⟩

lemma integral_trace_floor (tr : TraceInput Q) (faith : FaithfulSecond Q)
    (hp : p.Prime) (hp2 : 2 < p) (hpT : T^2 < p)
    (hm : p ≡ 1 [MOD modulus T]) (hΓ : Q 13 p Γ)
    (g : Γ) (z : ℍ) (hne : g • z ≠ z) :
    (T : ℝ)+1 ≤ |(SpecialLinearGroup.mapGL ℝ g.val).val.trace| := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨t,ht,⟨w⟩,ht2⟩ := nonscalar_integral_trace tr faith hΓ g z hne
  have hbig := trace_escape hp2 hpT hm w ht2
  rw [ht]
  exact_mod_cast (show (T:ℤ)+1 ≤ |t| by omega)

lemma traceLength_of_floor (g : Γ) (z : ℍ)
    (ht : (T : ℝ)+1 ≤ |(SpecialLinearGroup.mapGL ℝ g.val).val.trace|) :
    traceLength T ≤ dist (g • z) z := by
  have h := ht.trans (trace_displacement (SpecialLinearGroup.mapGL ℝ g.val) (by simp) z)
  change (T : ℝ)+1 ≤ 2 * cosh (dist (g • z) z / 2) at h
  have hh := (Real.arcosh_le_arcosh (by positivity : 0 < ((T:ℝ)+1)/2)
    (Real.cosh_pos (dist (g • z) z / 2))).mpr (by linarith)
  rw [Real.arcosh_cosh (by positivity)] at hh
  unfold traceLength
  linarith

theorem move_traceLength (tr : TraceInput Q) (faith : FaithfulSecond Q)
    (hp : p.Prime) (hp2 : 2 < p) (hpT : T^2 < p)
    (hm : p ≡ 1 [MOD modulus T]) (hΓ : Q 13 p Γ)
    (g : Γ) (z : ℍ) (hne : g • z ≠ z) :
    traceLength T ≤ dist (g • z) z := by
  have ht := integral_trace_floor tr faith hp hp2 hpT hm hΓ g z hne
  exact traceLength_of_floor g z ht

theorem systole_traceLength (tr : TraceInput Q) (faith : FaithfulSecond Q)
    (hp : p.Prime) (hp2 : 2 < p) (hpT : T^2 < p)
    (hm : p ≡ 1 [MOD modulus T]) (hΓ : Q 13 p Γ) (cl : ClosedSurface Γ) :
    traceLength T ≤ systole Γ := by
  obtain ⟨g,z,hne,he,_⟩ := Sys.shortest cl
  rw [he]
  exact move_traceLength tr faith hp hp2 hpT hm hΓ g z hne

theorem order_systole (hT : 3 ≤ T) (hpT : T^2 < p)
    (hm : p ≡ 1 [MOD modulus T]) (hΓ : orderFamily 13 p Γ) (cl : ClosedSurface Γ) :
    2 * arcosh (((T:ℝ)+1)/2) ≤ systole Γ :=
  systole_traceLength order_trace order_faithful hΓ.2.1 (by nlinarith) hpT hm hΓ cl

theorem order_essential_length (hT : 3 ≤ T) (hpT : T^2 < p)
    (hm : p ≡ 1 [MOD modulus T]) (hΓ : orderFamily 13 p Γ) (cl : ClosedSurface Γ)
    {x : OrbitSurface Γ} {c : Path x x} (hc : Sys.Essential c) :
    ENNReal.ofReal (2 * arcosh (((T:ℝ)+1)/2)) ≤ Sys.length Γ c :=
  (ENNReal.ofReal_le_ofReal (order_systole hT hpT hm hΓ cl)).trans (systole_le_loop cl hc)

theorem order_geodesic_length (hT : 3 ≤ T) (hpT : T^2 < p)
    (hm : p ≡ 1 [MOD modulus T]) (hΓ : orderFamily 13 p Γ) (cl : ClosedSurface Γ)
    {x : OrbitSurface Γ} {c : Path x x} {u : C(unitInterval,ℍ)}
    (hu : Sys.Lifts c u) (hs : Sys.Segment u) (hne : u 1 ≠ u 0) :
    2 * arcosh (((T:ℝ)+1)/2) ≤ (Sys.length Γ c).toReal := by
  obtain ⟨g,he⟩ := Sys.deck_endpoint hu
  rw [Sys.length_lift cl hu, hs.variation, ENNReal.toReal_ofReal dist_nonneg, ← he]
  exact move_traceLength order_trace order_faithful hΓ.2.1 (by nlinarith) hpT hm hΓ g (u 0)
    (by rw [he]; exact hne)

end Selberg
