import Plancherel
set_option autoImplicit false
noncomputable section
open Real Set Filter Topology
namespace Fill
open MeasureTheory UpperHalfPlane Matrix Q
open scoped MatrixGroups ContDiff

namespace Q
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
  {d : Area ν} {a : Frame Ω} {P : Set (Ω → ℝ)}

/-- Take limits of the quadratic forms before forming any quotient. -/
def moments (d : Area ν) (a : Frame Ω) (P : Set (Ω → ℝ)) : Set (ℝ × ℝ) :=
  {p | ∃ u, Test d a P u ∧ p = (mass2 d u, energy a d u)}

def completed (d : Area ν) (a : Frame Ω) (P : Set (Ω → ℝ)) : Set ℝ :=
  {r | ∃ p ∈ closure (moments d a P), 0 < p.1 ∧ p.2 / p.1 = r}

theorem gap_on_closure {p : ℝ × ℝ} (h : p ∈ closure (moments d a P)) :
    gap d a P * p.1 ≤ p.2 := by
  have hc : IsClosed {p : ℝ × ℝ | gap d a P * p.1 ≤ p.2} :=
    isClosed_le (continuous_const.mul continuous_fst) continuous_snd
  apply closure_minimal _ hc h
  rintro _ ⟨u,hu,rfl⟩
  exact by_definition hu

theorem unchanged_by_completion (h : (quotients d a P).Nonempty) :
    sInf (completed d a P) = gap d a P := by
  have hs : quotients d a P ⊆ completed d a P := by
    rintro _ ⟨u,hu,rfl⟩
    exact ⟨_,subset_closure ⟨u,hu,rfl⟩,hu.norm,rfl⟩
  have hlow : ∀ r ∈ completed d a P, gap d a P ≤ r := by
    rintro _ ⟨p,hp,hn,rfl⟩
    exact (le_div_iff₀ hn).mpr (gap_on_closure hp)
  exact le_antisymm (csInf_le_csInf ⟨_,hlow⟩ h hs) (le_csInf (h.mono hs) hlow)

theorem limit_rayleigh {m e : ℝ} {u : ℕ → Ω → ℝ} (ht : ∀ n, Test d a P (u n))
    (hm : Tendsto (fun n => mass2 d (u n)) atTop (𝓝 m))
    (he : Tendsto (fun n => energy a d (u n)) atTop (𝓝 e)) :
    gap d a P * m ≤ e :=
  le_of_tendsto_of_tendsto (hm.const_mul _) he
    (Eventually.of_forall (fun n => by_definition (ht n)))

end Q
end Fill

