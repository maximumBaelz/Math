import ESResults
import ESRestriction
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
attribute [-instance] ShtukaTheory.instIsAlgClosureRatQbar
attribute [-instance] SymmetricPowerDeduction.GlobalParameters₂.instIsGaloisRatOm
open NumberField Matrix IsDedekindDomain
open MainClauses.AbelianCuspForms
open MainClauses.ArithmeticGeometry.AbelianModularity
open MainClauses.ArithmeticGeometry.AbelGeometry
open MainClauses.ArithmeticGeometry.Place
open AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂ (GoodReductionAt)
open CharactersWithLocalConditions (Fld Qb G Zb IsFrob)
open AutomorphicTensorProduct (CF)
open AutomorphicRepresentation (Fam)
open LocalCorrespondence (WD LF Rec Irr lf EpsilonFactorFunction ArtinMapFamily IsLocalLanglandsData LocalFieldModel)
open LocalCorrespondence.LF (deg)
open WeilDeligneTheory (ptV WeilDeligneRep₂ LocalInertiaGroup WW)
open FontaineMazurTheory.Automorphy.CMFields (matrixOf)
open scoped Classical
namespace NumberFieldES.Upstream
variable {k : Fld} [NumberField k] {P : Pair k ℂ} {π : CF k} {v : Place k}
    {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec} {ψ : Fam k 2}

open MainClauses.ArithmeticGeometry (IsIrreducible IsSemisimple dual)
open MainClauses.ArithmeticGeometry.Model (CompatibleAlong IsTransport)
open AutomorphicRepresentationsGL (plE)
open AbelianMotives.ClassicalResults₂.WeightOneSystems (IsRec)

private theorem ss_of_irred {G E : Type} [Group G] [Field E]
    (τ : G →* GL (Fin 2) E) (h : IsIrreducible τ) : IsSemisimple τ := by
  intro W hW
  rcases h.2 W hW with rfl | rfl
  · exact ⟨⊤, fun _ _ _ => Submodule.mem_top, isCompl_bot_top⟩
  · refine ⟨⊥, ?_, isCompl_top_bot⟩
    intro g w hw
    rw [Submodule.mem_bot] at hw ⊢
    simp [hw]


/-- Compatibility of a constituent with the fixed family, on the identity chart. -/
theorem Linked.onChart (h : Linked ε r P π ψ) (ll : IsLocalLanglandsData a ε r)
    {ℓ : ℕ} [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) (c : Qb ≃ₐ[k] AlgebraicClosure k) :
    ∃ (d : ℕ) (t : Rep k ℓ 2), Constituent P.A (fun e => ι.symm (P.φ e)) d t ∧
      ∃ A, CompatibleAlong ι (RingEquiv.refl k) (cohomology c t.toMonoidHom) ψ A := by
  obtain ⟨w, _, hw⟩ := h.system
  obtain ⟨D, _, hD⟩ := h.belongs.2
  obtain ⟨d, ⟨t, ht⟩, _, hs⟩ := hD ℓ ι
  have H := hs t ht
  have hss := ss_of_irred _ (H.cuspidal.mpr h.belongs.1)
  have hchart : MainClauses.ArithmeticGeometry.Field.IsChart (RingEquiv.refl k)
      c.autCongr := by
    refine ⟨c.toRingEquiv, fun a => c.commutes a, ?_⟩
    intro g z
    change c (g (c.symm (c z))) = c (g z)
    rw [c.symm_apply_apply]
  have hrefl : ψ.Iso ψ := by
    constructor
    · exact fun v => ⟨1, by simp, fun _ => by simp⟩
    · exact fun τ => ⟨Representation.Equiv.refl _⟩
  obtain ⟨A, hA⟩ := H.models k _ _ hchart
  have ht' : IsTransport (RingEquiv.refl k) (MulEquiv.refl _) :=
    ⟨RingEquiv.refl _, fun _ => rfl, fun _ _ => rfl⟩
  have hrec := Results.automorphic_to_galois.1 a ε r ll k ℓ 2 ι
  have hh := (hrec.models k (RingEquiv.refl k)).2.2 _ (dual t.toMonoidHom) _ _ ht' hA.has
  exact ⟨d,t,ht,A,hh.2.2.2 H.geometric.1 hss ((H.matching ψ hw.1).mpr hrefl) c⟩

private theorem transfer_ρ {x : WeilDeligneTheory.Pt}
    {V U : WeilDeligneRep₂ x.k x.P ℂ 2} (hi : V.Iso U)
    (hh : ∀ u w, V.ρ u * V.ρ w = V.ρ w * V.ρ u) :
    ∀ u w, U.ρ u * U.ρ w = U.ρ w * U.ρ u := by
  obtain ⟨X,_,f⟩ := hi
  intro u w
  apply X.isUnit.mul_left_inj.mp
  rw [Matrix.mul_assoc, ← f, ← Matrix.mul_assoc, ← f, Matrix.mul_assoc, hh u w,
      Matrix.mul_assoc (U.ρ w), ← f, ← Matrix.mul_assoc (U.ρ w), ← f, Matrix.mul_assoc]

private theorem to_complex {x : WeilDeligneTheory.Pt} {ℓ : ℕ} [Fact ℓ.Prime]
    {V : WeilDeligneRep₂ x.k x.P (PadicAlgCl ℓ) 2}
    {U : WeilDeligneRep₂ x.k x.P ℂ 2}
    (ι : PadicAlgCl ℓ ≃+* ℂ) (iso : V.Iso (U.map ι.symm.toRingHom))
    (hh : ∀ u w, U.ρ u * U.ρ w = U.ρ w * U.ρ u) :
    ∀ u w, (V.map ι.toRingHom).ρ u * (V.map ι.toRingHom).ρ w =
      (V.map ι.toRingHom).ρ w * (V.map ι.toRingHom).ρ u := by
  obtain ⟨X,_,f⟩ := iso
  intro u w
  have he : V.ρ u * V.ρ w = V.ρ w * V.ρ u := by
    have H := congrArg ι.symm.toRingHom.mapMatrix (hh u w)
    rw [map_mul, map_mul] at H
    change (U.map ι.symm.toRingHom).ρ u * (U.map ι.symm.toRingHom).ρ w =
      (U.map ι.symm.toRingHom).ρ w * (U.map ι.symm.toRingHom).ρ u at H
    apply X.isUnit.mul_right_inj.mp
    rw [← Matrix.mul_assoc, f, Matrix.mul_assoc, f, ← Matrix.mul_assoc, H,
       ← Matrix.mul_assoc X.val, f, Matrix.mul_assoc _ X.val, f, ← Matrix.mul_assoc]
  exact (map_mul ι.toRingHom.mapMatrix _ _).symm.trans
    ((congrArg ι.toRingHom.mapMatrix he).trans (map_mul ι.toRingHom.mapMatrix _ _))

private theorem comm_cast {x y : WeilDeligneTheory.Pt} (he : x = y)
    (V : WeilDeligneRep₂ x.k x.P ℂ 2)
    (h : ∀ u w, (he ▸ V : WeilDeligneRep₂ y.k y.P ℂ 2).ρ u *
        (he ▸ V : WeilDeligneRep₂ y.k y.P ℂ 2).ρ w =
        (he ▸ V : WeilDeligneRep₂ y.k y.P ℂ 2).ρ w *
        (he ▸ V : WeilDeligneRep₂ y.k y.P ℂ 2).ρ u) :
    ∀ u w, V.ρ u * V.ρ w = V.ρ w * V.ρ u := by
  subst y
  exact h

/-- Commutativity on the motivically normalized parameter passes through
the Tate constituent to the local parameter of the same global family. -/
theorem Linked.comm_of_motivic (h : Linked ε r P π ψ) (ll : IsLocalLanglandsData a ε r)
    (hP : Belongs P π) (U : WeilDeligneRep₂ (ptV k v).k (ptV k v).P ℂ 2)
    (hr : IsRec (motivic π) v U) (hh : ∀ u w, U.ρ u * U.ρ w = U.ρ w * U.ρ u) :
    CommWeil (ψ.fin v) := by
  have H := Results.weights_zero_one_iff_abelian_varieties
  obtain ⟨ex, loc, _⟩ := H.2.2.2.1 k
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨ι⟩ := ex.complex 2
  obtain ⟨c⟩ := ex.closure
  obtain ⟨d,t,ht,A,hA⟩ := h.onChart ll ι c
  let lam := ι.symm.toRingHom.comp P.E.subtype
  obtain ⟨⟨V,hV⟩,_,e⟩ := ((loc P π hP).1 v).2.weilDeligne 2 lam c 2 d t ht
  have hc := to_complex (x := ptV k v) ι (e ι.symm (fun _ => rfl) V U hV hr) hh
  have forms := (Results.words.2.2.2.2.1 a ε r ll k k (RingEquiv.refl k)).1
  obtain ⟨hv, _, M, hM, hE⟩ := forms.places v
  have hv' : plE (RingEquiv.refl k) v = v := by
    apply HeightOneSpectrum.ext
    rw [hv]
    rfl
  have hs := hA.2 v
  unfold WeilDeligneDictionary.ptOf at hM
  rw [hv'] at hs hM
  have hi := hs V M hM hE hV
  have hm := comm_cast hM (M.fl (ψ.fin v)) (transfer_ρ (x := ptV k v) hi hc)
  intro u w
  simpa [LocalFieldModel.fl] using hm (M.θ u) (M.θ w)

theorem Linked.principal_of_motivic (h : Linked ε r P π ψ) (ll : IsLocalLanglandsData a ε r)
    (hP : Belongs P π) (good : PotentiallyGoodAt P.A v)
    (U : WeilDeligneRep₂ (ptV k v).k (ptV k v).P ℂ 2)
    (hr : IsRec (motivic π) v U) (hh : ∀ u w, U.ρ u * U.ρ w = U.ρ w * U.ρ u) :
    PrincipalAt P r ψ v := by
  have hc := h.comm_of_motivic ll hP U hr hh
  have hn := (h.reduction v).2.mp good
  exact ⟨good, hn, hc, fun σ hi => not_sc ll σ hi hc, not_discrete hn hc⟩

end NumberFieldES.Upstream
#print axioms NumberFieldES.Upstream.Linked.principal_of_motivic