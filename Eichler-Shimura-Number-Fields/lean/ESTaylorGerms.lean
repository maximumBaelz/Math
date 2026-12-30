import ESTaylorCombined

/-!
# Exactness via restriction to boundary germs

Here the ambient ordinary cocycles are Z, lower-degree cochains are Z₋,
and their counterparts on the ends are Y and Y₋. In the application Y₋
can be taken to consist of germs on the open collars of the ends, which
can be extended using a cutoff. Their quotient cohomology has to be
identified with the boundary cohomology used for the edge maps. These
geometric facts are inputs. The proof only lifts a primitive, without
lifting the target Hecke character or prescribing its boundary class.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open NumberField
open MainClauses.AbelianCuspForms
open MainClauses.ArithmeticGeometry.AbelianModularity
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF satI)
open scoped Classical
namespace NumberFieldES.Taylor

section Germs
variable {I H C L D Z Y W Z₀ Y₀ : Type}
  [AddCommGroup H] [Module ℂ H] [AddCommGroup C] [Module ℂ C]
  [AddCommGroup L] [Module ℂ L] [AddCommGroup Z] [Module ℂ Z]
  [AddCommGroup Y] [Module ℂ Y] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup Z₀] [Module ℂ Z₀] [AddCommGroup Y₀] [Module ℂ Y₀]
  {A : Comparison I H C L D} {res : H →ₗ[ℂ] W}

structure Germs (A : Comparison I H C L D) (res : H →ₗ[ℂ] W)
    (Z Y Z₀ Y₀ : Type)
    [AddCommGroup Z] [Module ℂ Z] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup Z₀] [Module ℂ Z₀] [AddCommGroup Y₀] [Module ℂ Y₀] where
  includeCompact : C →ₗ[ℂ] Z
  ordinary : Z →ₗ[ℂ] H
  boundary : Y →ₗ[ℂ] W
  ambientD : Z₀ →ₗ[ℂ] Z
  endD : Y₀ →ₗ[ℂ] Y
  cut : Z →ₗ[ℂ] Y
  lower : Z₀ →ₗ[ℂ] Y₀
  extension : Function.Surjective lower
  representatives : Function.Surjective ordinary
  cut_d : ∀ z, cut (ambientD z) = endD (lower z)
  support : Function.Exact includeCompact cut
  exact_classes : ∀ z, ordinary (ambientD z) = 0
  quotient : Function.Exact endD boundary
  restriction : ∀ z, res (ordinary z) = boundary (cut z)
  compatibility : ∀ c, ordinary (includeCompact c) = A.forget c

theorem Germs.exactness (G : Germs A res Z Y Z₀ Y₀) :
    Function.Exact A.forget res := by
  intro x
  constructor
  · intro hx
    obtain ⟨z,rfl⟩ := G.representatives x
    rw [G.restriction] at hx
    obtain ⟨u,hu⟩ := (G.quotient _).mp hx
    obtain ⟨v,rfl⟩ := G.extension u
    have hcut : G.cut (z - G.ambientD v) = 0 := by
      rw [map_sub, G.cut_d, hu, sub_self]
    obtain ⟨c,hc⟩ := (G.support _).mp hcut
    exact ⟨c, by rw [← G.compatibility, hc, map_sub, G.exact_classes, sub_zero]⟩
  · rintro ⟨c,rfl⟩
    rw [← G.compatibility, G.restriction, (G.support _).mpr ⟨c,rfl⟩, map_zero]
end Germs

section EndChart
variable {k : Fld} [NumberField k] {N : Ideal (𝓞 k)} {p : Good N} {w : 𝓞 k}
  {H C L D B Z Y Z₀ Y₀ : Type} [AddCommGroup H] [Module ℂ H]
  [AddCommGroup C] [Module ℂ C] [AddCommGroup L] [Module ℂ L]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z₀] [Module ℂ Z₀] [AddCommGroup Y₀] [Module ℂ Y₀]
  {A : Comparison (Operators N) H C L D}
  {W : B → Type} [∀ b, AddCommGroup (W b)] [∀ b, Module ℂ (W b)]
  {res : H →ₗ[ℂ] (∀ b, W b)}

def Germs.toRestriction (G : Germs A res Z Y Z₀ Y₀)
    (E : ∀ b, Edge k (W b)) (e : B → 𝓞 k) (he : ∀ b, e b ∉ p.val.asIdeal)
    (hp : let _ : Fintype (Residue p) := Fintype.ofFinite _
          ∀ b M, Chart p w (e b) M → ∀ z v,
            (E b).form (res (A.ordinary (.inl p) (G.ordinary z)) b) v =
              ∑ i, (E b).form (G.boundary (G.cut z) b)
                (fun j => conjugateRadical (M i) (v j))) :
    Restriction A W p w where
  edge := E
  res := res
  exactness := G.exactness
  denominator := e
  away := he
  pullback b M h x v := by
    obtain ⟨z,rfl⟩ := G.representatives x
    rw [hp b M h z v, G.restriction]
end EndChart
end NumberFieldES.Taylor
#print axioms NumberFieldES.Taylor.Germs.exactness
#print axioms NumberFieldES.Taylor.Germs.toRestriction

