import ESTaylorLevelOrbit
import ESCuspChoice

/-!
# From the U₁ orbit sum to the local convolution of end coefficients
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open NumberField
open CharactersWithLocalConditions (Fld)
open MainClauses.AbelianCuspForms (Place)
open scoped Classical
namespace NumberFieldES.Taylor.Ends

variable {k : Fld} [NumberField k] {N : Ideal (𝓞 k)} {p : Good N} {w : 𝓞 k}

def rightWindow (x : Windows k) (g : finiteGL k) : Windows k :=
  fun v => x v * (g v).val

theorem rightWindow_mul (x : Windows k) (g h : finiteGL k) :
    rightWindow x (g*h) = rightWindow (rightWindow x g) h := by
  funext v
  change x v * ((g v).val * (h v).val) = x v * (g v).val * (h v).val
  exact (mul_assoc _ _ _).symm

theorem rightWindow_packet (hw : RayGenerator p w) (x : Windows k)
    (M : Mat (𝓞 k)) (hm : M.det = w) :
    rightWindow x (hw.packet M hm) = rightAt p M x := by
  funext v
  by_cases hv : v = p.val
  · subst v
    simp only [rightWindow, rightAt, ↓reduceIte,hw.packet_val]
  · simp [rightWindow,rightAt,RayGenerator.packet,hv]

variable {B Z Z₀ V : Type} [AddCommGroup Z] [Module ℂ Z]
    [AddCommGroup Z₀] [Module ℂ Z₀] [AddCommGroup V] [Module ℂ V]
    {U : B → Subgroup (𝓞 k)ˣ} {T : ComplexMap U Z Z₀}

theorem convolution_of_level_sum (E : Coordinates T p V) (hw : RayGenerator p w)
    {S : Module.End ℂ Z}
    (hi : ∀ z x, ∀ u ∈ U₁ N, E.view z (rightWindow x u) = E.view z x)
    (hs : ∀ z x, E.view (S z) x =
      ∑ᶠ q ∈ hw.levelOrbit, E.view z (rightWindow x q.out)) :
    Convolution E w S := by
  obtain ⟨l,hl,_,_⟩ := hw.lifts 1 p.val.isPrime.one_notMem
  apply convolution_of_lift E hw hl
  intro z x
  have he := hw.level_sum l hl (fun g => E.view z (rightWindow x g))
    (fun g u hu => by
      rw [rightWindow_mul,hi _ _ u hu])
  rw [hs]
  unfold convAt
  simpa only [rightWindow_packet] using he

theorem action_of_level_sum (E : Coordinates T p V) (hw : RayGenerator p w)
    {S : Module.End ℂ Z}
    (hi : ∀ z x, ∀ u ∈ U₁ N, E.view z (rightWindow x u) = E.view z x)
    (hs : ∀ z x, E.view (S z) x =
      ∑ᶠ q ∈ hw.levelOrbit, E.view z (rightWindow x q.out)) (z : Z) :
    edgeMap U (T.r (S z)) = (1 + (Ideal.absNorm p.val.asIdeal : ℂ)) • edgeMap U (T.r z) :=
  E.action hw (convolution_of_level_sum E hw hi hs) z

variable {H C L D : Type} [AddCommGroup H] [Module ℂ H] [AddCommGroup C] [Module ℂ C]
    [AddCommGroup L] [Module ℂ L] {A : Comparison (Operators N) H C L D}

theorem compact_lift_of_level_sum [∀ b, (U b).FiniteIndex]
    (R : T.Realization A) (E : Coordinates T p V) (hw : RayGenerator p w)
    {S : Module.End ℂ Z}
    (hi : ∀ z x, ∀ u ∈ U₁ N, E.view z (rightWindow x u) = E.view z x)
    (hs : ∀ z x, E.view (S z) x =
      ∑ᶠ q ∈ hw.levelOrbit, E.view z (rightWindow x q.out))
    (ho : ∀ z, R.ordinary (T.classes (S z)) = A.ordinary (.inl p) (R.ordinary (T.classes z)))
    {x : H} {t : ℂ} (he : A.ordinary (.inl p) x = t • x)
    (hn : t ≠ 1 + (Ideal.absNorm p.val.asIdeal : ℂ)) :
    ∃ c, A.forget c = x :=
  R.lift S ho (action_of_level_sum E hw hi hs) he hn

end NumberFieldES.Taylor.Ends
#print axioms NumberFieldES.Taylor.Ends.compact_lift_of_level_sum
#print axioms NumberFieldES.Taylor.Ends.convolution_of_level_sum
#print axioms NumberFieldES.Taylor.Ends.action_of_level_sum