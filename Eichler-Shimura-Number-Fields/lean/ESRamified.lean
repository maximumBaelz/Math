import ESComparison

/-!
# Restriction at ramified primes of the quaternion algebra

For a totally real coefficient field E, an inertia generator of order m > 2
yields the quadratic field E(ζₘ) in the algebra commuting with D. At a finite
place λ away from p, the local Tate realization is recorded in `HasLocalAction`.
When D is ramified there, its action has rank one. A split quadratic extension
would then give a nontrivial idempotent in the opposite division algebra.
-/

set_option autoImplicit false
open Module NumberField
open scoped TensorProduct IntermediateField
namespace NumberFieldES.Ramification
noncomputable section

section Commutant

variable {F D V : Type} [Field F] [DivisionRing D] [Algebra F D]
    [FiniteDimensional F D] [AddCommGroup V] [Module F V] [Module D V]
    [IsScalarTower F D V]

/-- The local space is free of rank one over the quaternion division algebra.
Its algebra of D-linear endomorphisms consists of right multiplications. -/
theorem rank_one_commutant (hD : finrank F D = 4) (hV : finrank F V = 4) :
    finrank D V = 1 ∧ Nonempty (D ≃ₗ[D] V) ∧
      Nonempty (Module.End D V ≃ₐ[F] Dᵐᵒᵖ) := by
  have hmul := Module.finrank_mul_finrank F D V
  rw [hD, hV] at hmul
  have hr : finrank D V = 1 := by omega
  obtain ⟨e⟩ := Module.nonempty_linearEquiv_of_finrank_eq_one hr
  exact ⟨hr, ⟨e⟩, ⟨(e.symm.conjAlgEquiv F).trans (AlgEquiv.moduleEndSelf F).symm⟩⟩

/-- A projector commuting with the local division action is trivial. -/
theorem commuting_projector (hD : finrank F D = 4) (hV : finrank F V = 4)
    (e : Module.End F V) (hcomm : ∀ d : D, ∀ v, e (d • v) = d • e v)
    (he : e * e = e) : e = 0 ∨ e = 1 := by
  obtain ⟨_, _, ⟨ψ⟩⟩ := rank_one_commutant hD hV
  let u : Module.End D V := {
    toFun := e
    map_add' := e.map_add
    map_smul' := hcomm }
  have hu : u * u = u := LinearMap.ext fun v => DFunLike.congr_fun he v
  have heq : ψ u * (ψ u - 1) = 0 := by
    rw [mul_sub, mul_one, ← map_mul, hu, sub_self]
  rcases mul_eq_zero.mp heq with h | h
  · have h0 : u = 0 := ψ.injective (h.trans (map_zero ψ).symm)
    exact .inl (LinearMap.ext fun v => DFunLike.congr_fun h0 v)
  · have h1 : u = 1 := ψ.injective ((sub_eq_zero.mp h).trans (map_one ψ).symm)
    exact .inr (LinearMap.ext fun v => DFunLike.congr_fun h1 v)

/-- In a split quadratic algebra the idempotent (1,0) gives a nontrivial
projector under any faithful action. -/
theorem no_split_action {A : Type} [Ring A] [Algebra F A]
    (hD : finrank F D = 4) (hV : finrank F V = 4)
    (ρ : A →ₐ[F] Module.End F V) (hρ : Function.Injective ρ)
    (hcomm : ∀ a : A, ∀ d : D, ∀ v, ρ a (d • v) = d • ρ a v) :
    ¬ Nonempty (A ≃ₐ[F] F × F) := by
  rintro ⟨s⟩
  let x : F × F := (1, 0)
  have hx : x * x = x := by simp [x]
  have hp : ρ (s.symm x) * ρ (s.symm x) = ρ (s.symm x) := by
    rw [← map_mul, ← map_mul, hx]
  rcases commuting_projector hD hV _ (hcomm _) hp with h | h
  · have hz : x = 0 := s.symm.injective <| (hρ (h.trans (map_zero ρ).symm)).trans
      (map_zero s.symm).symm
    exact one_ne_zero (congrArg Prod.fst hz)
  · have ho : x = 1 := s.symm.injective <| (hρ (h.trans (map_one ρ).symm)).trans
      (map_one s.symm).symm
    exact zero_ne_one (congrArg Prod.snd ho)

/-- Extending an embedding of a field into the commuting algebra preserves
injectivity. Faithfulness is needed only on the ambient scalar extension. -/
theorem no_split_subfield {E K R : Type} [Field E] [Algebra E F]
    [Field K] [Algebra E K] [Ring R] [Algebra E R] [Nontrivial R]
    (hD : finrank F D = 4) (hV : finrank F V = 4) (i : K →ₐ[E] R)
    (ρ : F ⊗[E] R →ₐ[F] Module.End F V) (hρ : Function.Injective ρ)
    (hcomm : ∀ a, ∀ d : D, ∀ v, ρ a (d • v) = d • ρ a v) :
    ¬ Nonempty ((F ⊗[E] K) ≃ₐ[F] F × F) := by
  let φ : F ⊗[E] K →ₐ[F] F ⊗[E] R := Algebra.TensorProduct.lTensor F i
  have hi : Function.Injective φ :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := F) i.toLinearMap i.injective
  exact no_split_action hD hV (ρ.comp φ) (hρ.comp hi) (fun a => hcomm (φ a))

end Commutant

section Generator

variable {E Ω R : Type} [Field E] [NumberField E] [IsTotallyReal E]
    [Field Ω] [Algebra E Ω] [Ring R] [Algebra E R]

/-- A primitive root of order larger than two is not in a totally real
number field, even when the ambient field is not the complex numbers. -/
theorem not_in_real_field {m : ℕ} {ζ : Ω} (hm : 2 < m) (hζ : IsPrimitiveRoot ζ m) :
    ∀ a : E, a • (1 : Ω) ≠ ζ := by
  intro a ha
  rw [← Algebra.algebraMap_eq_smul_one] at ha
  rw [← ha] at hζ
  have ha' := hζ.of_map_of_injective (algebraMap E Ω).injective
  have hz := InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt hm ha'
  have hpos := Module.finrank_pos (R := ℚ) (M := E)
  rw [IsTotallyReal.finrank E, hz] at hpos
  exact (lt_irrefl _ hpos)

/-- The relation X²=tX−1 realizes the quadratic field E(ζ) in the
commuting algebra. The chosen embedding sends ζ to X. -/
theorem trace_embedding {m : ℕ} {ζ : Ω} (hm : 2 < m) (hζ : IsPrimitiveRoot ζ m)
    {t : E} (ht : algebraMap E Ω t = ζ + ζ⁻¹)
    {X : R} (hX : X * X = (-1 : E) • (1 : R) + t • X) :
    finrank E E⟮ζ⟯ = 2 ∧
      ∃ i : E⟮ζ⟯ →ₐ[E] R, i (IntermediateField.AdjoinSimple.gen E ζ) = X := by
  have hrel : ζ * ζ = (-1 : E) • (1 : Ω) + t • ζ := by
    rw [neg_smul, one_smul, Algebra.smul_def, ht, add_mul, inv_mul_cancel₀ (hζ.ne_zero (by omega))]
    abel
  let g : QuadraticAlgebra E (-1) t →ₐ[E] Ω := QuadraticAlgebra.lift ⟨ζ, hrel⟩
  have hi : Function.Injective g := by
    apply (QuadraticAlgebra.lift_injective_iff hrel).mpr
    exact (LinearIndependent.pair_iff' one_ne_zero).mpr (not_in_real_field hm hζ)
  have hint : IsIntegral E ζ := (hζ.isIntegral (by omega)).tower_top
  have he : g.range = E⟮ζ⟯.toSubalgebra := by
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic]
    exact QuadraticAlgebra.range_lift hrel
  let e : QuadraticAlgebra E (-1) t ≃ₐ[E] E⟮ζ⟯ :=
    (AlgEquiv.ofInjective g hi).trans (Subalgebra.equivOfEq _ _ he)
  have homega : e QuadraticAlgebra.omega = IntermediateField.AdjoinSimple.gen E ζ := by
    apply Subtype.ext
    change (0 : E) • (1 : Ω) + (1 : E) • ζ = ζ
    simp
  let j : QuadraticAlgebra E (-1) t →ₐ[E] R := QuadraticAlgebra.lift ⟨X, hX⟩
  refine ⟨e.toLinearEquiv.finrank_eq.symm.trans (QuadraticAlgebra.finrank_eq_two ..),
    j.comp e.symm.toAlgHom, ?_⟩
  change j (e.symm _) = X
  rw [← homega, e.symm_apply_apply]
  change (0 : E) • (1 : R) + (1 : E) • X = X
  simp

end Generator

variable {E D R F : Type} [Field E] [Ring D] [Algebra E D] [Ring R] [Algebra E R]
    [Field F] [Algebra E F]

/-- Local Tate realization used away from the residue characteristic p.
The acting algebra D and its commuting algebra R are both extended from E. -/
def HasLocalAction (E D R F : Type) [Field E] [Ring D] [Algebra E D] [Ring R]
    [Algebra E R] [Field F] [Algebra E F] : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module F V) (_ : Module (F ⊗[E] D) V)
    (_ : IsScalarTower F (F ⊗[E] D) V), finrank F V = 4 ∧
      ∃ ρ : F ⊗[E] R →ₐ[F] Module.End F V, Function.Injective ρ ∧
        ∀ a, ∀ d : F ⊗[E] D, ∀ v, ρ a (d • v) = d • ρ a v

/-- In dimension four, having no zero divisors makes the scalar extension
of D a division algebra. The split local product is then impossible. -/
theorem no_split_at_ramified [Nontrivial R] {K : Type} [Field K] [Algebra E K]
    (hD : finrank E D = 4) (i : K →ₐ[E] R) (hact : HasLocalAction E D R F)
    (hram : IsDomain (F ⊗[E] D)) :
    ¬ Nonempty ((F ⊗[E] K) ≃ₐ[F] F × F) := by
  obtain ⟨V, _, _, _, _, hV, ρ, hρ, hc⟩ := hact
  have hd : finrank F (F ⊗[E] D) = 4 := (Module.finrank_baseChange ..).trans hD
  have : Module.Finite F (F ⊗[E] D) := Module.finite_of_finrank_pos (by rw [hd]; decide)
  let : DivisionRing (F ⊗[E] D) := divisionRingOfFiniteDimensional F _
  exact no_split_subfield hd hV i ρ hρ hc

end
end NumberFieldES.Ramification

namespace NumberFieldES.Block
open Ramification

variable {E Ω D S R Γ : Type} [Field E] [NumberField E] [IsTotallyReal E]
    [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra E Ω] [Group Γ] [Finite Γ]
    [IsCyclic Γ] [Ring D] [Algebra ℚ D] [Algebra E D]
    [Ring S] [Algebra ℚ S] [Ring R] [Nontrivial R] [Algebra E R] [Algebra ℚ R]
    {H : CSA.{0,0} ℚ} {q : ℕ}

/-- A generator of cyclic inertia produces the whole quadratic field and
specifies its embedding into the algebra of operators commuting with D. -/
theorem Fibre.inertia_quadratic (A : Fibre E Ω D S R Γ H q) (hm : 2 < Nat.card Γ) :
    ∃ (x : Γ) (ζ : Ω), orderOf x = Nat.card Γ ∧ IsPrimitiveRoot ζ (Nat.card Γ) ∧
      finrank E E⟮ζ⟯ = 2 ∧
      ∃ i : E⟮ζ⟯ →ₐ[E] R, i (IntermediateField.AdjoinSimple.gen E ζ) = A.X x := by
  obtain ⟨x, hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Γ)
  have hi := (faithful_base A.r A.base).comp A.inj
  obtain ⟨t, ζ, hζ, ht, he⟩ := cyclotomic_trace A.r A.base A.X hi A.det x
  rw [hx] at hζ
  refine ⟨x, ζ, hx, hζ, trace_embedding hm hζ ht ?_⟩
  rw [neg_smul, one_smul, Algebra.smul_def, ← he, add_mul, ← map_mul A.X (x⁻¹) x,
    inv_mul_cancel, map_one]
  abel

set_option maxHeartbeats 1200000 in
/-- At a finite place λ away from p, ramification of D precludes
splitting of E(ζ) over E. Splitting is expressed by the product
decomposition of the tensor product over the actual completion. -/
theorem Fibre.ramified_non_split (A : Fibre E Ω D S R Γ H q) (hm : 2 < Nat.card Γ)
    (p : ℕ) (htate : ∀ w : Brauer.FinitePlace E, Brauer.residuePrime w ≠ p →
      HasLocalAction E D R (w.adicCompletion E)) :
    ∃ ζ : Ω, IsPrimitiveRoot ζ (Nat.card Γ) ∧ finrank E E⟮ζ⟯ = 2 ∧
      ∀ w : Brauer.FinitePlace E, Brauer.residuePrime w ≠ p →
        IsDomain (w.adicCompletion E ⊗[E] D) →
        ¬ Nonempty ((w.adicCompletion E ⊗[E] E⟮ζ⟯) ≃ₐ[w.adicCompletion E]
          (w.adicCompletion E × w.adicCompletion E)) := by
  obtain ⟨_, ζ, _, hζ, hk, i, _⟩ := A.inertia_quadratic hm
  exact ⟨ζ, hζ, hk, fun w hw => no_split_at_ramified A.rankD i (htate w hw)⟩

/-- Primitive roots of the same order give the same subfield of Ω.
The local conclusion therefore holds for any choice of the primitive root. -/
theorem Fibre.ramified_non_split_forall (A : Fibre E Ω D S R Γ H q)
    (hm : 2 < Nat.card Γ) {η : Ω} (hη : IsPrimitiveRoot η (Nat.card Γ))
    (w : Brauer.FinitePlace E) (hact : HasLocalAction E D R (w.adicCompletion E))
    (hram : IsDomain (w.adicCompletion E ⊗[E] D)) :
    finrank E E⟮η⟯ = 2 ∧
      ¬ Nonempty ((w.adicCompletion E ⊗[E] E⟮η⟯) ≃ₐ[w.adicCompletion E]
        (w.adicCompletion E × w.adicCompletion E)) := by
  obtain ⟨_, ζ, _, hζ, hk, i, _⟩ := A.inertia_quadratic hm
  have : NeZero (Nat.card Γ) := ⟨by omega⟩
  have he : E⟮η⟯ = E⟮ζ⟯ := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_simple_le_iff]
      obtain ⟨k, _, he⟩ := hζ.eq_pow_of_pow_eq_one hη.pow_eq_one
      rw [← he]
      exact pow_mem (IntermediateField.mem_adjoin_simple_self E ζ) k
    · rw [IntermediateField.adjoin_simple_le_iff]
      obtain ⟨k, _, he⟩ := hη.eq_pow_of_pow_eq_one hζ.pow_eq_one
      rw [← he]
      exact pow_mem (IntermediateField.mem_adjoin_simple_self E η) k
  rw [he]
  exact ⟨hk, no_split_at_ramified A.rankD i hact hram⟩

end NumberFieldES.Block

#print axioms NumberFieldES.Ramification.rank_one_commutant
#print axioms NumberFieldES.Ramification.no_split_subfield
#print axioms NumberFieldES.Block.Fibre.inertia_quadratic
#print axioms NumberFieldES.Block.Fibre.ramified_non_split

#print axioms NumberFieldES.Block.Fibre.ramified_non_split_forall
