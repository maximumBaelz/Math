import Densities
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Infimum
import Diamonds
import TheoremB
set_option autoImplicit false
noncomputable section
open Real Set Filter Topology
namespace Fill


open MeasureTheory UpperHalfPlane Matrix Q
open scoped MatrixGroups ContDiff
namespace Surface

open CongruenceSubgroup Metric
/-- The preimage in SL₂(ℤ) of the image of Γ(N) in PSL₂(ℤ). -/
def signedGamma (N : ℕ) : Subgroup G where
  carrier := {g | g ∈ Gamma N ∨ -g ∈ Gamma N}
  one_mem' := Or.inl (Gamma N).one_mem
  mul_mem' ha hb := by
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact Or.inl ((Gamma N).mul_mem ha hb)
    · exact Or.inr (by simpa only [mul_neg] using (Gamma N).mul_mem ha hb)
    · exact Or.inr (by simpa only [neg_mul] using (Gamma N).mul_mem ha hb)
    · exact Or.inl (by simpa only [neg_mul_neg] using (Gamma N).mul_mem ha hb)
  inv_mem' ha := by
    rcases ha with ha | ha
    · exact Or.inl ((Gamma N).inv_mem ha)
    · exact Or.inr (by simpa using (Gamma N).inv_mem ha)

theorem gamma_le_signed (N : ℕ) : Gamma N ≤ signedGamma N := fun _ h => Or.inl h

instance signedGamma_finiteIndex (N : ℕ) [NeZero N] : (signedGamma N).FiniteIndex :=
  Subgroup.finiteIndex_of_le (gamma_le_signed N)

/-- Count each projective coset once. Independent lifts of opposite cosets
in SL₂(ℤ)/Γ(N) could give two different translates in the same orbit. -/
abbrev Sheets (N : ℕ) := G ⧸ signedGamma N
def tile {N : ℕ} (q : Sheets N) := (fun z : ℍ => (q.out • z : ℍ)) ⁻¹' ModularGroup.fd
def region (N : ℕ) := ⋃ q : Sheets N, tile q
def area (N : ℕ) : Measure ℍ := volume.restrict (region N)

theorem cover (N : ℕ) (z : ℍ) : ∃ g ∈ Gamma N, ∃ q : Sheets N, (g • z : ℍ) ∈ tile q := by
  obtain ⟨g,hg⟩ := ModularGroup.exists_smul_mem_fd z
  let q : Sheets N := QuotientGroup.mk g
  have ht : ((q.out⁻¹*g) • z : ℍ) ∈ tile q := by
    change (q.out • ((q.out⁻¹*g) • z) : ℍ) ∈ ModularGroup.fd
    rwa [mul_smul,smul_inv_smul]
  have hm : q.out⁻¹*g ∈ signedGamma N := QuotientGroup.eq.mp (Quotient.out_eq q)
  rcases hm with hm | hm
  · exact ⟨_,hm,q,ht⟩
  · exact ⟨_,hm,q,by rwa [ModularGroup.SL_neg_smul]⟩

theorem tile_vol {N : ℕ} (q : Sheets N) : volume (tile q) = volume ModularGroup.fd :=
  measure_preimage_smul volume (q.out.mapGL ℝ) ModularGroup.fd

def tests (N : ℕ) : Set (ℍ → ℝ) :=
  {u | (∃ f : ℂ → ℝ, ContDiffOn ℝ ∞ f Lift.H ∧ ∀ z : ℍ, f z = u z) ∧
    ∀ g ∈ Gamma N, ∀ z : ℍ, u (g • z) = u z}

def filledTests (N : ℕ) : Set (ℍ → ℝ) :=
  {u | u ∈ tests N ∧ ∀ g : G, ∃ f : ℂ → ℝ, ContDiffOn ℝ ∞ f (ball 0 1) ∧
    ∀ z : ℍ, u (g • z) = f (qcoord N z)}

theorem shifted {N : ℕ} {u : ℍ → ℝ} (h : u ∈ tests N) (c : ℝ) : translate u c ∈ tests N := by
  obtain ⟨⟨f,hf,he⟩,hi⟩ := h
  exact ⟨⟨fun z => f z - c, hf.sub contDiffOn_const, fun z => congrArg (fun x => x-c) (he z)⟩,
    fun g hg z => congrArg (fun x => x-c) (hi g hg z)⟩

theorem regularity {N : ℕ} (hn : 0 < N) {u : ℍ → ℝ} (h : u ∈ filledTests N) :
    Continuous u ∧ ∃ B, ∀ z, ‖u z‖ ≤ B := by
  let : NeZero N := ⟨hn.ne'⟩
  obtain ⟨⟨⟨f,hf,he⟩,hi⟩,ext⟩ := h
  refine ⟨(hf.continuousOn.comp_continuous continuous_coe (fun z => z.im_pos)).congr he,?_⟩
  let r := Real.exp (-(A N/2))
  have ha := A_pos hn
  have hr : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hb (q : Sheets N) : ∃ B, ∀ z ∈ tile q, ‖u z‖ ≤ B := by
    obtain ⟨v,hv,ev⟩ := ext q.out⁻¹
    obtain ⟨C,hC⟩ := (isCompact_closedBall (0:ℂ) r).exists_bound_of_continuousOn
      (hv.continuousOn.mono (closedBall_subset_ball hr))
    refine ⟨C, fun z hz => ?_⟩
    have ht := mul_lt_mul_of_pos_left (height (z:= q.out • z) hz) ha
    have eq := ev (q.out • z)
    rw [inv_smul_smul] at eq
    rw [eq]
    apply hC
    rw [mem_closedBall,dist_zero_right,q_norm]
    exact Real.exp_le_exp.mpr (by linarith)
  choose b hbound using hb
  obtain ⟨B,hB⟩ := Finite.exists_le b
  refine ⟨B,fun z => ?_⟩
  obtain ⟨g,hg,q,hq⟩ := cover N z
  rw [← hi g hg]
  exact (hbound q _ hq).trans (hB q)

def coords : Frame ℍ := fun z => ⟨horiz z,vert z,horiz_zero z,vert_zero z⟩

end Surface
end Fill
