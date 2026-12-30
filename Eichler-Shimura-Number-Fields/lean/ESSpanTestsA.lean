import ESFiniteRam
import ESSpanC
import ESWeilData
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open NumberField Matrix
open CharactersWithLocalConditions (Fld G Qb Zb IsFrob)
open WeilDeligneTheory (ptV Pt WeilDeligneRep₂ LocalInertiaGroup)
open MainClauses.AbelianCuspForms
open MainClauses.ArithmeticGeometry.AbelianModularity
open MainClauses.ArithmeticGeometry.AbelGeometry
open AbelianMotives.ClassicalResults₂.WeightOneSystems
open AutomorphicTensorProduct (CF)
open FontaineMazurTheory.Automorphy.CMFields (matrixOf)
open NumberFieldES.Conductor (J)
open scoped Classical TensorProduct
namespace NumberFieldES.TateAction
open Ramification
variable {k : Fld} [NumberField k] {P : Pair k ℂ} {π : CF k} {v : Place k}
    {ℓ : ℕ} [Fact ℓ.Prime]


theorem zero_transfer {t : Rep k ℓ 2} (c : Qb ≃ₐ[k] AlgebraicClosure k)
    {V : WeilDeligneRep₂ (ptV k v).k (ptV k v).P (PadicAlgCl ℓ) 2}
    {U : WeilDeligneRep₂ (ptV k v).k (ptV k v).P ℂ 2} {i : ℂ →+* PadicAlgCl ℓ}
    (iso : V.Iso (U.map i))
    (att : WeilDeligneTheory.IsAttachedWeilDeligne (ptV k v).k (ptV k v).P
      (matrixOf (cohomology c t.toMonoidHom)) V)
    (hn : U.N = 0) (w : (ptV k v).W)
    (hw : w.val ∈ J (ptV k v) ∨ IsFrob (ptV k v).k (ptV k v).P w.val⁻¹)
    (hz : (U.ρ w).trace = 0) :
    ∃ σ : GaloisGroup k, (t σ).val.trace = 0 ∧ (t σ).val.det = i (U.ρ w).det := by
  obtain ⟨b,τ,hb,_,e⟩ := att
  obtain ⟨X,f,g⟩ := iso
  have hn' : V.N = 0 := by
    apply X.isUnit.mul_left_cancel
    rw [f,mul_zero]
    change i.mapMatrix U.N * X.val = 0
    rw [hn,map_zero,zero_mul]
  have hm : matrixOf (cohomology c t.toMonoidHom) w.val = V.ρ w := by
    have d : ∃ a : ℤ, ∃ x ∈ J (ptV k v), w.val = b ^ a * x := by
      rcases hw with hu|hf
      · exact ⟨0,_,hu,by simp⟩
      · refine ⟨1,(w.val⁻¹ * b)⁻¹, Subgroup.inv_mem _ ?_, ?_⟩
        · simpa using frob_ratio (x := ptV k v) hb hf
        · rw [zpow_one,_root_.mul_inv_rev,inv_inv,mul_inv_cancel_left]
    obtain ⟨a,x,hx,he⟩ := d
    rw [e a x hx w he,hn',smul_zero,IsNilpotent.exp_zero,mul_one]
  have hf : w.val ∈ k.fixingSubgroup := by
    rcases hw with h|h
    · exact h.2
    · simpa using Subgroup.inv_mem k.fixingSubgroup h.1
  let u : Gal(Qb/k) := k.fixingSubgroupEquiv ⟨w.val,hf⟩
  let σ := (c.autCongr u)⁻¹
  have hw' : (t σ).valᵀ = V.ρ w := by
    rw [← hm,show w.val = u.restrictScalars ℚ from rfl,matrixOf_restrictScalars]
    rw [show σ = (c.autCongr u)⁻¹ by rfl,map_inv]
    rfl
  have eq : i.mapMatrix (U.ρ w) = X.val * (t σ).valᵀ * (X⁻¹).val := by
    rw [hw',g,Matrix.mul_assoc,Units.mul_inv,mul_one]
    rfl
  refine ⟨σ, ?_, ?_⟩
  · have htr : i ((U.ρ w).trace) = (t σ).val.trace := by
      rw [AddMonoidHom.map_trace]
      change Matrix.trace (i.mapMatrix (U.ρ w)) = _
      rw [eq,Matrix.trace_units_conj,Matrix.trace_transpose]
    rwa [hz,map_zero,eq_comm] at htr
  · rw [RingHom.map_det,eq,Matrix.det_units_conj,Matrix.det_transpose]

open LocalCorrespondence (Rec EpsilonFactorFunction ArtinMapFamily IsLocalLanglandsData)
open AutomorphicRepresentation (Fam)
open Upstream

variable {D : Type} [DivisionRing D] [CharZero D] [Algebra P.E D]
    {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec} {ψ : Fam k 2}


def SquareRam (P : Pair k ℂ) (D : Type) [DivisionRing D] [Algebra P.E D]
    (v : Place k) (q : ℕ) : Prop :=
  ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime), (ℓ : 𝓞 k) ∉ v.asIdeal ∧
  ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : Algebra P.E L)
    (_ : Algebra ℚ_[ℓ] L) (_ : FiniteDimensional ℚ_[ℓ] L),
    (¬ Nonempty ((L ⊗[P.E] D) ≃ₐ[L] Matrix (Fin 2) (Fin 2) L)) ∧
    ∃ a : L, a^2 = -(q : L)

theorem SquareRam.away {q : ℕ} (h : SquareRam P D v q) : NonsplitAway P D v := by
  obtain ⟨ℓ,hl,ha,L,hL,hc,he,hq,hf,hns,_⟩ := h
  exact ⟨ℓ,hl,ha,L,hL,hc,he,hq,hf,hns⟩

theorem SquareRam.of_padic (ram : RamifiedAt P D ℓ) (away : (ℓ : 𝓞 k) ∉ v.asIdeal)
    {q : ℕ} (hs : ∃ a : ℚ_[ℓ], a^2 = -(q : ℚ_[ℓ])) : SquareRam P D v q := by
  obtain ⟨L,hL,hc,he,hq,hf,hns⟩ := ram
  obtain ⟨b,hb⟩ := hs
  exact ⟨ℓ,‹Fact ℓ.Prime›,away,L,hL,hc,he,hq,hf,hns,algebraMap ℚ_[ℓ] L b,
    by rw [←map_pow,hb,map_neg,map_natCast]⟩

theorem nonzero_at_square (hp : ParallelTwo π) (hb : Belongs P π)
    (hi : P.Index 2) (M : Lie.RationalModel P D)
    (ll : IsLocalLanglandsData a ε r) (link : Linked ε r P π ψ)
    {U : WeilDeligneRep₂ (ptV k v).k (ptV k v).P ℂ 2}
    (hU : IsRec (motivic π) v U)
    (w : (ptV k v).W)
    (hw : w.val ∈ J (ptV k v) ∨ IsFrob (ptV k v).k (ptV k v).P w.val⁻¹)
    {q : ℕ} (hd : (U.ρ w).det = q) (hs : SquareRam P D v q) :
    (U.ρ w).trace ≠ 0 := by
  intro hz
  have hg := hs.away.good hp hb hi M
  have hn := (link.good_iff_motivic ll hb U hU).mp hg
  obtain ⟨ℓ,hℓ,away,L, _, _, _, _, _, hns,b,hb'⟩ := hs
  have h := Results.weights_zero_one_iff_abelian_varieties
  obtain ⟨ex,loc,_⟩ := h.2.2.2.1 k
  let _ : NumberField P.E := (ex.form P).1
  have hc := (h.2.1 a ε r ll k).1.1
  let j : L →ₐ[ℚ_[ℓ]] PadicAlgCl ℓ := IsAlgClosed.lift
  let _ : Algebra L (PadicAlgCl ℓ) := j.toRingHom.toAlgebra
  let _ : IsScalarTower ℚ_[ℓ] L (PadicAlgCl ℓ) :=
    IsScalarTower.of_algebraMap_eq (fun u => (j.commutes u).symm)
  let lam := j.toRingHom.comp (algebraMap P.E L)
  obtain ⟨c⟩ := ex.closure
  obtain ⟨⟨ι,hι⟩,n,t,ht⟩ := (ex.part P 2 ℓ hi).2 lam
  have hrk := ((loc P π hb).2 ℓ lam c n 2 t ht).1.trans hp.1
  subst n
  obtain ⟨⟨V,hV⟩,_,e⟩ := ((loc P π hb).1 v).2.weilDeligne ℓ lam c 2 2 t ht
  have iso := e ι hι V U hV hU
  have att := (hV.resolve_right (fun h => away h.1)).2
  obtain ⟨σ,hz',hd'⟩ := zero_transfer (k := k) (v := v) (t := t) c iso att hn w hw hz
  refine hns (Span.split_trace L hc M hi t ht σ hz' b ?_)
  rw [hd',hd,map_natCast,← map_pow,hb',map_neg,map_natCast]

open ESFrobenius Conductor
attribute [-instance] WeilDeligneTheory.Pt.instNumberFieldSubtypeQbMemFldK
local instance spanField (x : Pt) : NumberField x.k where
  to_finiteDimensional := x.fd

theorem no_inversion_of_trace {Γ : Type} [Group Γ] [Finite Γ]
    (r : Γ →* Matrix (Fin 2) (Fin 2) ℂ) (hi : Function.Injective r)
    (u : Γ) (hu : 2 < orderOf u) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (ha : IsUnit A) (ht : A.trace ≠ 0) : A * r u ≠ r (u⁻¹) * A := by
  intro h
  have hz : r u - r (u⁻¹) ≠ 0 := by
    intro he
    have hu' := hi (sub_eq_zero.mp he)
    have hs : u ^ 2 = 1 := by rw [pow_two]; exact (congrArg (u * ·) hu').trans (mul_inv_cancel u)
    exact hu.not_ge (Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one hs))
  exact ht (Linear.swapping_square _ _ ha hz
    (Block.reverse_difference r u A h) _ _ (Block.quadratic A)).1

theorem comm_of_traces (x : Pt) {p : ℕ} (hp : p.Prime) (hpI : (p : Zb) ∈ x.P)
    (F : G) (hF : IsFrob x.k x.P F) (U : WeilDeligneRep₂ x.k x.P ℂ 2)
    (hdet : ∀ w : x.W, w.val ∈ J x → (U.ρ w).det = 1)
    (hI : ∀ w : x.W, w.val ∈ J x → (U.ρ w).trace ≠ 0)
    (htrace : (U.ρ (⟨F, Subgroup.subset_closure hF⟩ : x.W)).trace ≠ 0) :
    ∀ u v, U.ρ u * U.ρ v = U.ρ v * U.ρ u := by
  let _ : Fact p.Prime := ⟨hp⟩
  let ρ := weilInertia x U
  let r := (Units.coeHom _).comp ρ.range.subtype
  let j := U.ρ (⟨F, Subgroup.subset_closure hF⟩ : x.W)
  obtain ⟨hfin, hunit, φ, W, hn, hw, hc, ht, he⟩ := weil_action x hp hpI F hF U
  have hi : Function.Injective r := fun _ _ h => Subtype.ext (Units.ext h)
  have hd (u : ρ.range) : (r u).det = 1 := by
    obtain ⟨w, rfl⟩ := ρ.rangeRestrict_surjective u
    exact hdet (Subgroup.inclusion (in_weil_group x) w) w.property
  have htr (u : ρ.range) : (r u).trace ≠ 0 := by
    obtain ⟨w,rfl⟩ := ρ.rangeRestrict_surjective u
    exact hI (Subgroup.inclusion (in_weil_group x) w) w.property
  have hcyc : IsCyclic ρ.range := by
    apply ESWild.inertia_cyclic r hi hd W hw
    intro u y hu h
    have hlo : 2 < orderOf u := by
      split at hu <;> have := hp.two_le <;> omega
    apply no_inversion_of_trace r hi u hlo (r y) ((Group.isUnit y).map r) (htr y)
    rw [←map_mul,←map_mul,mul_inv_eq_iff_eq_mul.mp h]
  have hno (u : ρ.range) (hu : obstructionOrder (orderOf u))
      (_ : p ∣ orderOf u ∨ orderOf u ∣ Ideal.absNorm x.v.asIdeal + 1) : φ u ≠ u⁻¹ := by
    intro heq
    have hlo : 2 < orderOf u := by
      rcases hu with ⟨h1,⟨k,hk⟩⟩ | h4
      · have := h1.two_le
        omega
      · omega
    apply no_inversion_of_trace r hi u hlo j hunit htrace
    rw [← heq]
    exact he u
  obtain ⟨_, hjc, _⟩ := frobenius_on_cyclic hp r hi hd W hw φ j hunit he ht hno
  exact weil_commute x F hF U hcyc (fun u => (hjc u).eq)

open MainClauses.ArithmeticGeometry.Place
variable {I : Ideal (𝓞 k)}

theorem by_two_squares (hp : ParallelTwo π) (h : ArithmeticData π P 2 I)
    (M : Lie.RationalModel P D) (ll : IsLocalLanglandsData a ε r)
    (link : Linked ε r P π ψ) (hw : Trivial π)
    (h1 : SquareRam P D v 1) (hq : SquareRam P D v (Ideal.absNorm v.asIdeal)) :
    PrincipalAt P r ψ v ∧ Even (orderAt I v) := by
  have hb := h.matched.1
  have hi := h.matched.2.2.2.2.1
  have good := hq.away.good hp hb hi M
  obtain ⟨U,hU,hI,hF⟩ := matched_parameter (v := v) hp hw hb
  obtain ⟨p,f,F,hf,ha,hb',_⟩ := weil_data (ptV k v) U
  let w : (ptV k v).W := ⟨F, Subgroup.subset_closure hf⟩
  have htr : (U.ρ w⁻¹).trace ≠ 0 :=
    nonzero_at_square hp hb hi M ll link hU w⁻¹ (.inr (by simpa [w] using hf)) (hF F hf) hq
  have htr' : (U.ρ w).trace ≠ 0 := by
    intro he
    apply htr
    rw [trace_geometric (ptV k v) U w⁻¹,inv_inv,he,mul_zero]
  have hc := comm_of_traces (ptV k v) ha hb' F hf U hI
    (fun u hum => nonzero_at_square hp hb hi M ll link hU u (.inl hum)
      (by simpa using hI u hum) h1) htr'
  refine ⟨link.principal_of_motivic ll hb good U hU hc, ?_⟩
  have hz := (link.good_iff_motivic ll hb U hU).mp good
  obtain ⟨V,hV,hn,hc',hd⟩ := Untwist.motivic_to_unitary U hU hz
    (fun u z _ _ => hc u z) hI
  exact form_even_inertia hp V hV (h.exactIdeal.2 v) hn hc' hd

end NumberFieldES.TateAction
#print axioms NumberFieldES.TateAction.by_two_squares

