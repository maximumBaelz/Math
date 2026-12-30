import ESCuspAdelic
/-! Independence of the local convolution from the choice of representatives. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2900000
open NumberField
open MainClauses.AbelianCuspForms hiding Rep
open MainClauses.ArithmeticGeometry.AbelianModularity
open CharactersWithLocalConditions (Fld)
open scoped Classical
namespace NumberFieldES.Taylor.Ends
variable {k : Fld} [NumberField k]
variable {N : Ideal (𝓞 k)} {p : Good N} {w : 𝓞 k}

theorem change_representatives {M L : Option (Residue p) → Mat (𝓞 k)}
    (one : ∀ i, Double !![iv p.val w,0;0,1] ((M i).map (iv p.val)))
    (hm : LocalBranches p w M) (hl : LocalBranches p w L) :
    ∃ σ : Equiv.Perm (Option (Residue p)), ∀ i, ∃ B : IntegralGL p.val,
      (M i).map (iv p.val) = (L (σ i)).map (iv p.val) * B.val := by
  choose s hs using fun i => ((hl _).mp (one i)).exists
  have inj : Function.Injective s := by
    intro i j h
    obtain ⟨A,ha⟩ := hs i
    obtain ⟨B,hb⟩ := hs j
    apply ((hm _).mp (one i)).unique
    · exact ⟨1,by simp⟩
    · refine ⟨B⁻¹ * A, ?_⟩
      rw [ha,h,hb,mul_assoc,← Units.val_mul,← mul_assoc,mul_inv_cancel,one_mul]
  exact ⟨Equiv.ofBijective s (Finite.injective_iff_bijective.mp inj),hs⟩

theorem change_level {M L : Mat (𝓞 k)} (A : IntegralGL p.val)
    (ha : M.map (iv p.val) = L.map (iv p.val) * A.val) (x : Windows k) :
    sameLevel N (rightAt p M x) (rightAt p L x) := by
  intro v
  by_cases hv : v = p.val
  · subst v
    refine ⟨A,?_,fun h => (p.property h).elim⟩
    simp only [rightAt,↓reduceIte,rationalAt,ha]
    change x p.val * (jv p.val).mapMatrix (L.map (iv p.val) * A.val) =
      x p.val * (jv p.val).mapMatrix (L.map (iv p.val)) * (jv p.val).mapMatrix A.val
    rw [map_mul,mul_assoc]
  · exact ⟨1,by simp [rightAt,hv],fun _ => map_one _⟩

variable {B Z Z₀ V : Type} [AddCommGroup Z] [Module ℂ Z]
    [AddCommGroup Z₀] [Module ℂ Z₀] [AddCommGroup V] [Module ℂ V]
    {U : B → Subgroup (𝓞 k)ˣ} {T : ComplexMap U Z Z₀}

def convAt (E : Coordinates T p V) (M : Option (Residue p) → Mat (𝓞 k))
    (z : Z) (x : Windows k) : V :=
  let _ : Fintype (Residue p) := Fintype.ofFinite _
  ∑ i, E.view z (rightAt p (M i) x)

theorem convAt_eq (E : Coordinates T p V) {M L : Option (Residue p) → Mat (𝓞 k)}
    (one : ∀ i, Double !![iv p.val w,0;0,1] ((M i).map (iv p.val)))
    (hm : LocalBranches p w M) (hl : LocalBranches p w L) (z : Z) (x : Windows k) :
    convAt E M z x = convAt E L z x := by
  let _ : Fintype (Residue p) := Fintype.ofFinite _
  obtain ⟨σ,hσ⟩ := change_representatives one hm hl
  unfold convAt
  apply Fintype.sum_equiv σ
  intro i
  obtain ⟨A,ha⟩ := hσ i
  exact E.level _ _ _ (change_level (p := p) A ha x)

theorem convolution_of_one (E : Coordinates T p V) {M : Option (Residue p) → Mat (𝓞 k)}
    (one : ∀ i, Double !![iv p.val w,0;0,1] ((M i).map (iv p.val)))
    (hm : LocalBranches p w M) {S : Module.End ℂ Z}
    (h : ∀ z x, E.view (S z) x = convAt E M z x) : Convolution E w S := by
  intro L hl z x
  exact (h z x).trans (convAt_eq E one hm hl z x)

theorem convolution_of_lift (E : Coordinates T p V) (hw : RayGenerator p w)
    {l : Residue p → 𝓞 k} (hl : ∀ t, Ideal.Quotient.mk p.val.asIdeal (l t) = t)
    {S : Module.End ℂ Z} (h : ∀ z x, E.view (S z) x = convAt E (branch w l) z x) :
    Convolution E w S := by
  apply convolution_of_one E _ (hw.local_branches l hl) h
  intro i
  have eq : (branch w l i).map (iv p.val) =
      branch (iv p.val w) (fun t => iv p.val (l t)) i := by
    ext a b
    cases i <;> fin_cases a <;> fin_cases b <;> simp [branch]
  rw [eq]
  exact branch_double _ _ _

theorem fixed_convolution (E : Coordinates T p V) (hw : RayGenerator p w)
    (S : Module.End ℂ Z) :
    Convolution E w S ↔ ∃ l : Residue p → 𝓞 k,
      (∀ t, Ideal.Quotient.mk p.val.asIdeal (l t) = t) ∧
      ∀ z x, E.view (S z) x = convAt E (branch w l) z x := by
  constructor
  · intro hc
    obtain ⟨l,hl,_,_⟩ := hw.lifts 1 p.val.isPrime.one_notMem
    exact ⟨l,hl,hc _ (hw.local_branches l hl)⟩
  · rintro ⟨l,hl,h⟩
    exact convolution_of_lift E hw hl h

end NumberFieldES.Taylor.Ends
#print axioms NumberFieldES.Taylor.Ends.convolution_of_lift
#print axioms NumberFieldES.Taylor.Ends.fixed_convolution