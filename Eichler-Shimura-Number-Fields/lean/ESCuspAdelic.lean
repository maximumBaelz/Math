import ESCuspMapping
import ESCuspTransfer
import ESTaylorAdaptedCusp
/-!
# Spherical convolution on the top radical coefficient

Coordinates are indexed by finite matrices so that right translation at
a single place is written without dependent casts. A function on finite
adeles may be extended by zero off its domain. The inputs are the level
invariance of the coordinates, rational triangular covariance of a single
coefficient, and the ordinary local convolution. There is no assumption
about the action on boundary classes.
-/
noncomputable section
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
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

abbrev Windows (k : Fld) [NumberField k] := ∀ v : Place k, Mat (Vk v)
def window (x : finiteGL k) : Windows k := fun v => (x v).val

def rational (M : Mat (𝓞 k)) (x : Windows k) : Windows k :=
  fun v => rationalAt M v * x v

def rightAt (p : Good N) (M : Mat (𝓞 k)) (x : Windows k) : Windows k :=
  fun v => if v = p.val then x v * rationalAt M v else x v

def sameLevel (N : Ideal (𝓞 k)) (x y : Windows k) : Prop :=
  ∀ v : Place k, ∃ B : IntegralGL v, x v = y v * (embedGL v B).val ∧
    (v.asIdeal ∣ N → reduceGL N v B = 1)

theorem correction {x : finiteGL k} (hx : AdaptedCusp p x) {M : Mat (𝓞 k)}
    (hm : ∀ v : Place k, v ≠ p.val → FixesAt N v (x v) M) :
    sameLevel N (rational M (window x)) (rightAt p M (window x)) := by
  intro v
  by_cases hv : v = p.val
  · subst v
    exact ⟨1, by simp [rational,rightAt,window,hx.atPrime],fun _ => map_one _⟩
  · simp [rightAt,hv]
    exact hm v hv

variable {B Z Z₀ V : Type} [AddCommGroup Z] [Module ℂ Z]
    [AddCommGroup Z₀] [Module ℂ Z₀] [AddCommGroup V] [Module ℂ V]
    {U : B → Subgroup (𝓞 k)ˣ} {T : ComplexMap U Z Z₀}

/-- A coefficient of ordinary cocycles, evaluated in each cusp chart.
The right level condition is only needed for the principal congruence
subgroup. In particular this also works for larger levels. -/
structure Coordinates (T : ComplexMap U Z Z₀) (p : Good N) (V : Type)
    [AddCommGroup V] [Module ℂ V] where
  cusp : B → finiteGL k
  adapted : ∀ b, AdaptedCusp p (cusp b)
  view : Z →ₗ[ℂ] (Windows k → V)
  coeff : V →ₗ[ℂ] TopForm k
  level : ∀ z x y, sameLevel N x y → view z x = view z y
  equivariance : ∀ z (M : Mat (𝓞 k)), M 1 0 = 0 →
    (∀ σ : k →+* ℝ, 0 < σ (M.det : k)) → ∀ x v,
      coeff (view z (rational M x)) v =
        coeff (view z x) (fun j => conjugateRadical M (v j))
  radical_part : ∀ b z, (T.r z b).1.val = coeff (view z (window (cusp b)))

/-- Ordinary right convolution on a local coset system. The coordinates
need not give a faithful description away from the ends. -/
def Convolution (E : Coordinates T p V) (w : 𝓞 k) (S : Module.End ℂ Z) : Prop :=
  let _ : Fintype (Residue p) := Fintype.ofFinite _
  ∀ M, LocalBranches p w M → ∀ z x,
    E.view (S z) x = ∑ i, E.view z (rightAt p (M i) x)

variable (E : Coordinates T p V) (hw : RayGenerator p w)
    {S : Module.End ℂ Z} (hc : Convolution E w S)

include hc in
theorem Coordinates.pullback (b : B) (M : Option (Residue p) → Mat (𝓞 k))
    (hd : ∀ i, (M i).det = w) (ht : ∀ i, M i 1 0 = 0)
    (hp : ∀ σ : k →+* ℝ, 0 < σ (w : k))
    (hl : LocalBranches p w M)
    (hf : ∀ v : Place k, v ≠ p.val → ∀ i, FixesAt N v (E.cusp b v) (M i))
    (z : Z) (v : Fin (Module.finrank ℚ k) → k) :
    let _ : Fintype (Residue p) := Fintype.ofFinite _
    (T.r (S z) b).1.val v =
      ∑ i, (T.r z b).1.val (fun j => conjugateRadical (M i) (v j)) := by
  let _ : Fintype (Residue p) := Fintype.ofFinite _
  dsimp only
  rw [E.radical_part, hc M hl, map_sum, eval_sum, E.radical_part]
  apply Finset.sum_congr rfl
  intro i _
  have h := correction (E.adapted b) (M := M i) (fun u hu => hf u hu i)
  rw [← E.level z _ _ h]
  exact E.equivariance z _ (ht i) (by rw [hd]; exact hp) _ _

include hw hc in
theorem Coordinates.action (z : Z) :
    edgeMap U (T.r (S z)) = (1 + (Ideal.absNorm p.val.asIdeal : ℂ)) • edgeMap U (T.r z) := by
  funext b
  obtain ⟨e,l,he,hch,hl,hf⟩ := hw.realized (E.adapted b)
  apply Subtype.ext
  apply AlternatingMap.ext
  intro v
  exact (E.pullback hc b (branch w l) hch.det hch.triangular hw.positive hl hf z v).trans
    (hw.top_trace l (T.r z b).1.val v)

variable {H C L D : Type} [AddCommGroup H] [Module ℂ H] [AddCommGroup C] [Module ℂ C]
    [AddCommGroup L] [Module ℂ L] {A : Comparison (Operators N) H C L D}

include hw hc in
theorem compact_lift [∀ b, (U b).FiniteIndex] (R : T.Realization A)
    (hs : ∀ z, R.ordinary (T.classes (S z)) = A.ordinary (.inl p) (R.ordinary (T.classes z)))
    {x : H} {t : ℂ} (he : A.ordinary (.inl p) x = t • x)
    (hn : t ≠ 1 + (Ideal.absNorm p.val.asIdeal : ℂ)) :
    ∃ c, A.forget c = x :=
  R.lift S hs (E.action hw hc) he hn

end NumberFieldES.Taylor.Ends
#print axioms NumberFieldES.Taylor.Ends.compact_lift
