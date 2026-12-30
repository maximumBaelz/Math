import ESCuspBar
/-!
# Relative cochains for the cusp comparison

The relative cocycles are pairs (z,u) satisfying r(z) = d u on the ends.
Using these pairs allows the chain map r to be arbitrary, without assuming
surjectivity on local primitives. Ordinary classes and the restriction map
are constructed by taking the indicated quotients.
-/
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
variable {B Z Z₀ : Type} [AddCommGroup Z] [Module ℂ Z]
    [AddCommGroup Z₀] [Module ℂ Z₀]

abbrev EndsClosed (U : B → Subgroup (𝓞 k)ˣ) := ∀ b, Closed (U b)
abbrev EndsLower (U : B → Subgroup (𝓞 k)ˣ) := ∀ b, Lower (U b)
abbrev EndsClasses (U : B → Subgroup (𝓞 k)ˣ) := ∀ b, ↥(fixed (U b))

def endD (U : B → Subgroup (𝓞 k)ˣ) : EndsLower U →ₗ[ℂ] EndsClosed U :=
  LinearMap.pi fun b => (coboundary (U b)).comp (LinearMap.proj b)
def edgeMap (U : B → Subgroup (𝓞 k)ˣ) : EndsClosed U →ₗ[ℂ] EndsClasses U :=
  LinearMap.pi fun b => (top (U b)).comp (LinearMap.proj b)

variable {U : B → Subgroup (𝓞 k)ˣ}

theorem edge_exact [∀ b, (U b).FiniteIndex] : Function.Exact (endD U) (edgeMap U) := by
  intro z
  constructor
  · intro hz
    have hp (b : B) : ∃ u, coboundary (U b) u = z b :=
      (top_exact (U b) _).mp (congrFun hz b)
    choose u hu using hp
    exact ⟨u,funext hu⟩
  · rintro ⟨u,rfl⟩
    rfl

/-- Closed cochains Z, cochains one degree below Z₀, and the restriction
to the truncated bar model of the ends. -/
structure ComplexMap (U : B → Subgroup (𝓞 k)ˣ) (Z Z₀ : Type)
    [AddCommGroup Z] [Module ℂ Z] [AddCommGroup Z₀] [Module ℂ Z₀] where
  d : Z₀ →ₗ[ℂ] Z
  r : Z →ₗ[ℂ] EndsClosed U
  lower : Z₀ →ₗ[ℂ] EndsLower U
  chain : ∀ c, r (d c) = endD U (lower c)

namespace ComplexMap
variable (T : ComplexMap U Z Z₀)

abbrev Ordinary := Z ⧸ LinearMap.range T.d
def classes : Z →ₗ[ℂ] T.Ordinary := (LinearMap.range T.d).mkQ

def res : T.Ordinary →ₗ[ℂ] EndsClasses U :=
  (LinearMap.range T.d).liftQ ((edgeMap U).comp T.r) (by
    rintro _ ⟨x,rfl⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, T.chain]
    rfl)

theorem res_classes (z : Z) : T.res (T.classes z) = edgeMap U (T.r z) := rfl

def difference : (Z × EndsLower U) →ₗ[ℂ] EndsClosed U := T.r.coprod (-endD U)
abbrev Relative := LinearMap.ker T.difference
def forget : T.Relative →ₗ[ℂ] T.Ordinary :=
  (T.classes.comp (LinearMap.fst ℂ Z (EndsLower U))).comp T.Relative.subtype

theorem rel_criterion (z : Z) (u : EndsLower U) :
    (z,u) ∈ T.Relative ↔ T.r z = endD U u := by
  change T.r z + -(endD U u) = 0 ↔ _
  rw [← sub_eq_add_neg, sub_eq_zero]

theorem map_exact [∀ b, (U b).FiniteIndex] : Function.Exact T.forget T.res := by
  intro c
  obtain ⟨z,rfl⟩ := (LinearMap.range T.d).mkQ_surjective c
  change T.res (T.classes z) = 0 ↔ _
  rw [T.res_classes]
  constructor
  · intro h
    obtain ⟨u,hu⟩ := (edge_exact _).mp h
    exact ⟨⟨(z,u),(T.rel_criterion _ _).mpr hu.symm⟩,rfl⟩
  · rintro ⟨⟨⟨x,y⟩,hx⟩,he⟩
    change T.classes x = T.classes z at he
    rw [← T.res_classes, ← he, T.res_classes]
    exact (edge_exact _).mpr ⟨y,((T.rel_criterion _ _).mp hx).symm⟩

/-- The mapping cylinder gives surjectivity in the lower degree by
allowing an independent end cochain, without a global cutoff choice. -/
def germs [∀ b, (U b).FiniteIndex] {I L D : Type} [AddCommGroup L] [Module ℂ L]
    (A : Comparison I T.Ordinary T.Relative L D) (hA : A.forget = T.forget) :
    Germs A T.res (Z × EndsLower U) (EndsClosed U)
      (Z₀ × EndsLower U) (EndsLower U) where
  includeCompact := T.Relative.subtype
  ordinary := T.classes.comp (LinearMap.fst ℂ _ _)
  boundary := edgeMap U
  ambientD := T.d.prodMap LinearMap.id
  endD := Ends.endD U
  cut := T.difference
  lower := T.lower.coprod (-LinearMap.id)
  extension u := ⟨(0,-u),by
    change T.lower 0 + -(-u) = u
    rw [map_zero,neg_neg,zero_add]⟩
  representatives x := by
    obtain ⟨z,rfl⟩ := (LinearMap.range T.d).mkQ_surjective x
    exact ⟨(z,0),rfl⟩
  cut_d := by
    rintro ⟨x,y⟩
    change T.r (T.d x) + - (endD U y) = endD U (T.lower x + -y)
    rw [T.chain,map_add,map_neg]
  support z := by
    constructor
    · intro h; exact ⟨⟨z,h⟩,rfl⟩
    · rintro ⟨u,rfl⟩; exact u.property
  exact_classes := by
    rintro ⟨x,y⟩
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x,rfl⟩
  quotient := edge_exact
  restriction := by
    rintro ⟨x,y⟩
    change T.res (T.classes x) = edgeMap U (T.r x + -endD U y)
    rw [T.res_classes,map_add,map_neg,(edge_exact _).mpr ⟨y,rfl⟩,neg_zero,add_zero]
  compatibility := by rw [hA]; intro c; rfl


variable {N : Ideal (𝓞 k)} {p : Good N}
    {H C L D : Type} [AddCommGroup H] [Module ℂ H] [AddCommGroup C] [Module ℂ C]
    [AddCommGroup L] [Module ℂ L] {A : Comparison (Operators N) H C L D}

/-- Comparisons on the ordinary quotient and on the relative complex.
The latter is only needed in the direction toward compactly supported
closed forms. Neither comparison mentions a restricted class. -/
structure Realization (A : Comparison (Operators N) H C L D) where
  ordinary : T.Ordinary ≃ₗ[ℂ] H
  relative : T.Relative →ₗ[ℂ] C
  compatible : ∀ c, A.forget (relative c) = ordinary (T.forget c)

variable {T}

theorem Realization.lift [∀ b, (U b).FiniteIndex] (R : T.Realization A)
    (S : Module.End ℂ Z)
    (hs : ∀ z, R.ordinary (T.classes (S z)) = A.ordinary (.inl p) (R.ordinary (T.classes z)))
    (ha : ∀ z, edgeMap U (T.r (S z)) =
      (1 + (Ideal.absNorm p.val.asIdeal : ℂ)) • edgeMap U (T.r z))
    {x : H} {t : ℂ} (he : A.ordinary (.inl p) x = t • x)
    (hn : t ≠ 1 + (Ideal.absNorm p.val.asIdeal : ℂ)) :
    ∃ c, A.forget c = x := by
  obtain ⟨u,rfl⟩ := R.ordinary.surjective x
  obtain ⟨z,rfl⟩ := (LinearMap.range T.d).mkQ_surjective u
  have hx : T.classes (S z) = t • T.classes z := by
    apply R.ordinary.injective
    rw [map_smul,hs]
    exact he
  have hr : T.res (T.classes z) = 0 := by
    by_contra h
    apply hn
    apply smul_left_injective ℂ h
    change t • T.res (T.classes z) = (1 + (Ideal.absNorm p.val.asIdeal : ℂ)) • T.res (T.classes z)
    rw [← map_smul, ← hx, T.res_classes, T.res_classes,ha]
  obtain ⟨c,hc⟩ := (T.map_exact _).mp hr
  exact ⟨R.relative c, (R.compatible c).trans (congrArg R.ordinary hc)⟩

end ComplexMap
end NumberFieldES.Taylor.Ends
#print axioms NumberFieldES.Taylor.Ends.ComplexMap.map_exact
#print axioms NumberFieldES.Taylor.Ends.ComplexMap.germs
#print axioms NumberFieldES.Taylor.Ends.ComplexMap.Realization.lift