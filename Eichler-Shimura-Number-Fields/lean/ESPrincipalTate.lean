import ESChartB
import ESWeilDeterminant
import ESTateKernelModel
import ESPrimeTransport

/-!
# Shared inertia kernels in all components of the Tate module

A fixed motivic parameter acquires the zero-monodromy and commutation
properties of the given complex family on a single chart.  Every
coefficient embedding then identifies its Tate constituent with this
same parameter after a scalar extension.  This also identifies the
kernels, even when the coefficient field is larger than the rationals.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 230000
noncomputable section
attribute [-instance] ShtukaTheory.instIsAlgClosureRatQbar
attribute [-instance] SymmetricPowerDeduction.GlobalParameters₂.instIsGaloisRatOm
open NumberField Matrix IsDedekindDomain
open MainClauses.AbelianCuspForms
open MainClauses.ArithmeticGeometry.AbelianModularity
open MainClauses.ArithmeticGeometry.AbelGeometry
open CharactersWithLocalConditions (Fld Qb G Zb IsFrob)
open AutomorphicTensorProduct (CF)
open AutomorphicRepresentation (Fam)
open LocalCorrespondence (WD LF Rec Irr lf EpsilonFactorFunction ArtinMapFamily IsLocalLanglandsData LocalFieldModel)
open WeilDeligneTheory (Pt ptV WeilDeligneRep₂ LocalInertiaGroup WW)
open FontaineMazurTheory.Automorphy.CMFields (matrixOf)
open AutomorphicRepresentationsGL (plE)
open AbelianMotives.ClassicalResults₂.WeightOneSystems (IsRec)
open NumberFieldES.Conductor (J in_weil_group)
open scoped Classical
namespace NumberFieldES.Upstream
variable {k : Fld} [NumberField k] {P : Pair k ℂ} {π : CF k} {v : Place k}
    {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec} {ψ : Fam k 2}
    {ℓ d : ℕ} [Fact ℓ.Prime]

def AbelWD {x : Pt} {F : Type} [Field F] (V : WeilDeligneRep₂ x.k x.P F 2) : Prop :=
  V.N = 0 ∧ ∀ u w, V.ρ u * V.ρ w = V.ρ w * V.ρ u

theorem AbelWD.cast {x y : Pt} (he : x = y)
    {V : WeilDeligneRep₂ x.k x.P ℂ 2} (h : AbelWD (x := x) V) :
    AbelWD (x := y) (he ▸ V) := by
  subst y
  exact h

theorem AbelWD.iso {x : Pt} {F : Type} [Field F]
    {V U : WeilDeligneRep₂ x.k x.P F 2} (hi : V.Iso U) :
    AbelWD (x := x) V ↔ AbelWD (x := x) U := by
  obtain ⟨X,hN,f⟩ := hi
  constructor
  · rintro ⟨hn,hh⟩
    constructor
    · apply X.isUnit.mul_left_inj.mp
      rw [← hN,hn,mul_zero,zero_mul]
    intro u w
    apply X.isUnit.mul_left_inj.mp
    rw [Matrix.mul_assoc, ← f, ← Matrix.mul_assoc, ← f, Matrix.mul_assoc, hh u w,
      Matrix.mul_assoc (U.ρ w), ← f, ← Matrix.mul_assoc (U.ρ w), ← f, Matrix.mul_assoc]
  · rintro ⟨hn,hh⟩
    constructor
    · apply X.isUnit.mul_right_inj.mp
      rw [hN,hn,mul_zero,zero_mul]
    intro u w
    apply X.isUnit.mul_right_inj.mp
    rw [← Matrix.mul_assoc, f, Matrix.mul_assoc, f, ← Matrix.mul_assoc, hh u w,
       ← Matrix.mul_assoc X.val, f, Matrix.mul_assoc _ X.val, f, ← Matrix.mul_assoc]

theorem AbelWD.map {x : Pt} {F B : Type} [Field F] [Field B]
    (V : WeilDeligneRep₂ x.k x.P F 2) (i : F →+* B) :
    AbelWD (x := x) (V.map i) ↔ AbelWD (x := x) V := by
  have inj : Function.Injective (i.mapMatrix : Matrix (Fin 2) (Fin 2) F →+* _) := by
    intro A B e
    ext a b
    exact i.injective (congrFun (congrFun e a) b)
  unfold AbelWD
  change (i.mapMatrix V.N = 0 ∧ ∀ u w, i.mapMatrix (V.ρ u) * i.mapMatrix (V.ρ w) =
    i.mapMatrix (V.ρ w) * i.mapMatrix (V.ρ u)) ↔ _
  simp only [← map_mul, inj.eq_iff, map_eq_zero_iff _ inj]

theorem Linked.motivic_abel (h : Linked ε r P π ψ) (ll : IsLocalLanglandsData a ε r)
    (hP : Belongs P π) (hn : (ψ.fin v).N = 0) (hc : CommWeil (ψ.fin v))
    (U : WeilDeligneRep₂ (ptV k v).k (ptV k v).P ℂ 2) (hr : IsRec (motivic π) v U) :
    AbelWD (x := ptV k v) U := by
  have H := Results.weights_zero_one_iff_abelian_varieties
  obtain ⟨ex, loc, _⟩ := H.2.2.2.1 k
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨ι⟩ := ex.complex 2
  obtain ⟨c⟩ := ex.closure
  obtain ⟨d,t,ht,A,hA⟩ := h.onChart ll ι c
  let lam := ι.symm.toRingHom.comp P.E.subtype
  obtain ⟨⟨V,hV⟩,_,e⟩ := ((loc P π hP).1 v).2.weilDeligne 2 lam c 2 d t ht
  have hi := e ι.symm (fun _ => rfl) V U hV hr
  have forms := (Results.words.2.2.2.2.1 a ε r ll k k (RingEquiv.refl k)).1
  obtain ⟨hv, _, M, hM, hE⟩ := forms.places v
  have hv' : plE (RingEquiv.refl k) v = v := by
    apply HeightOneSpectrum.ext
    rw [hv]
    rfl
  have hs := hA.2 v
  unfold WeilDeligneDictionary.ptOf at hM
  rw [hv'] at hs hM
  have iso := hs V M hM hE hV
  apply (AbelWD.map (x := ptV k v) U ι.symm.toRingHom).mp
  apply (AbelWD.iso (x := ptV k v) hi).mp
  apply (AbelWD.map (x := ptV k v) V ι.toRingHom).mp
  apply (AbelWD.iso (x := ptV k v) iso).mpr
  apply AbelWD.cast hM
  exact ⟨hn,fun u w => hc (M.θ.symm u) (M.θ.symm w)⟩

theorem Linked.attached_abel (h : Linked ε r P π ψ) (ll : IsLocalLanglandsData a ε r)
    (hP : Belongs P π) (hi : P.Index d) (hn : (ψ.fin v).N = 0) (hc : CommWeil (ψ.fin v))
    (away : (ℓ : 𝓞 k) ∉ v.asIdeal) (lam : P.E →+* PadicAlgCl ℓ) (t : Rep k ℓ 2)
    (ht : Constituent P.A (fun e => lam (P.toImageField e)) d t)
    (c : Qb ≃ₐ[k] AlgebraicClosure k)
    (U : WeilDeligneRep₂ (ptV k v).k (ptV k v).P ℂ 2) (hr : IsRec (motivic π) v U) :
    ∃ (V : WeilDeligneRep₂ (ptV k v).k (ptV k v).P (PadicAlgCl ℓ) 2)
      (i : ℂ →+* PadicAlgCl ℓ), V.Iso (U.map i) ∧
      WeilDeligneTheory.IsAttachedWeilDeligne (ptV k v).k (ptV k v).P
        (matrixOf (cohomology c t.toMonoidHom)) V ∧ AbelWD (x := ptV k v) V := by
  obtain ⟨ex,loc,_⟩ := Results.weights_zero_one_iff_abelian_varieties.2.2.2.1 k
  obtain ⟨i,he⟩ := ((ex.part P d ℓ hi).2 lam).1
  obtain ⟨⟨V,hV⟩,_,e⟩ := ((loc P π hP).1 v).2.weilDeligne ℓ lam c 2 d t ht
  have hiso := e i he V U hV hr
  refine ⟨V,i.toRingHom,hiso,(hV.resolve_right (fun a => away a.1)).2,?_⟩
  apply (AbelWD.iso (x := ptV k v) hiso).mpr
  exact (AbelWD.map (x := ptV k v) U i.toRingHom).mpr (h.motivic_abel ll hP hn hc U hr)

open GoodReduction (PrimeAbove)
open scoped Pointwise

theorem prime_chart {v : Place k} (Q : PrimeAbove v) :
    ∃ c : Qb ≃ₐ[k] AlgebraicClosure k,
      ∀ x : 𝓞 Qb, RingOfIntegers.mapAlgEquiv c x ∈ Q.val ↔ x ∈ (ptV k v).P := by
  obtain ⟨c⟩ := (Results.weights_zero_one_iff_abelian_varieties.2.2.2.1 k).1.closure
  have his : IsGalois k Qb := IsGalois.mk
  have hQ := Q.property.1
  have hv := Q.property.2
  have hx := (ptV k v).max
  let f := (RingOfIntegers.mapAlgEquiv c).toRingEquiv.toRingHom
  let p := Q.val.comap f
  have hp : p.under (𝓞 k) = v.asIdeal := by
    ext x
    have he : f (algebraMap (𝓞 k) _ x) = algebraMap (𝓞 k) _ x := by
      exact RingOfIntegers.ext (c.commutes _)
    change f _ ∈ Q.val ↔ _
    rw [he,Ideal.mem_of_liesOver Q.val v.asIdeal]
  obtain ⟨b,hb⟩ := Potential.primes_conjugate (K := k) (L := Qb) (ptV k v).P p
    ((show (ptV k v).P.under (𝓞 k) = v.asIdeal from (ptV k v).ov).trans hp.symm)
  refine ⟨b.trans c,fun x => ?_⟩
  change b • x ∈ p ↔ _
  rw [hb,Ideal.smul_mem_pointwise_smul_iff]

theorem attached_at {x : Pt} {R : G → Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)}
    {V : WeilDeligneRep₂ x.k x.P (PadicAlgCl ℓ) 2}
    (ha : WeilDeligneTheory.IsAttachedWeilDeligne x.k x.P R V)
    (hn : V.N = 0) {g : G} (hg : g ∈ J x ∨ IsFrob x.k x.P g) :
    ∃ w : x.W, w.val = g⁻¹ ∧ R g⁻¹ = V.ρ w := by
  obtain ⟨b,t,hb,_,e⟩ := ha
  rcases hg with hi|hf
  · have h := (J x).inv_mem hi
    let w : x.W := ⟨g⁻¹,in_weil_group x h⟩
    exact ⟨w, rfl, by simpa [hn,IsNilpotent.exp_zero] using e 0 _ h w (by simp [w])⟩
  · let w := (⟨g, Subgroup.subset_closure hf⟩ : x.W)⁻¹
    have hσ : (g * b)⁻¹ ∈ J x := (J x).inv_mem (by simpa using Ramification.frob_ratio (x := x) hb hf)
    have hw : (w : G) = b ^ (1 : ℤ) * (g * b)⁻¹ := by
      change g⁻¹ = b ^ (1 : ℤ) * (g * b)⁻¹
      rw [zpow_one, _root_.mul_inv_rev, mul_inv_cancel_left]
    refine ⟨w,rfl,?_⟩
    change R w.val = _
    rw [e 1 _ hσ w hw, hn,smul_zero,IsNilpotent.exp_zero,mul_one]


def liftG (c : Qb ≃ₐ[k] AlgebraicClosure k) (g : GaloisGroup k) : G :=
  (c.autCongr.symm g).restrictScalars ℚ

theorem prime_chart_lift {Q : PrimeAbove v} {c : Qb ≃ₐ[k] AlgebraicClosure k}
    (e : ∀ x : 𝓞 Qb, RingOfIntegers.mapAlgEquiv c x ∈ Q.val ↔ x ∈ (ptV k v).P)
    (g : GaloisGroup k) (m : ℕ) (hg : ∀ y : 𝓞 (AlgebraicClosure k), g • y - y ^ m ∈ Q.val) :
    ∀ x : 𝓞 Qb, liftG c g • x - x ^ m ∈ (ptV k v).P := by
  intro x
  let f := RingOfIntegers.mapAlgEquiv c
  have he : f (liftG c g • x) = g • f x := by
    apply RingOfIntegers.ext
    change c (c.symm (g (c x.val))) = g (c x.val)
    rw [c.apply_symm_apply]
  apply (e _).mp
  change f _ ∈ Q.val
  rw [map_sub, map_pow, he]
  exact hg _

theorem prime_chart_inertia {Q : PrimeAbove v} {c : Qb ≃ₐ[k] AlgebraicClosure k}
    (e : ∀ x : 𝓞 Qb, RingOfIntegers.mapAlgEquiv c x ∈ Q.val ↔ x ∈ (ptV k v).P)
    (g : GaloisGroup k) (hg : ∀ y : 𝓞 (AlgebraicClosure k), g • y - y ∈ Q.val) :
    liftG c g ∈ J (ptV k v) := by
  refine ⟨Ideal.mem_inertia.mpr ?_, (k.fixingSubgroupEquiv.symm (c.autCongr.symm g)).property⟩
  simpa using prime_chart_lift e g 1 (by simpa using hg)

theorem prime_chart_frob {Q : PrimeAbove v} {c : Qb ≃ₐ[k] AlgebraicClosure k}
    (e : ∀ x : 𝓞 Qb, RingOfIntegers.mapAlgEquiv c x ∈ Q.val ↔ x ∈ (ptV k v).P)
    (g : GaloisGroup k) (hg : ∀ y : 𝓞 (AlgebraicClosure k),
      g • y - y ^ Ideal.absNorm v.asIdeal ∈ Q.val) :
    IsFrob (ptV k v).k (ptV k v).P (liftG c g) := by
  refine ⟨(k.fixingSubgroupEquiv.symm (c.autCongr.symm g)).property,?_⟩
  change ∀ x : 𝓞 Qb, liftG c g • x - x ^ Nat.card (𝓞 k ⧸ (ptV k v).P.under (𝓞 k)) ∈ _
  rw [show (ptV k v).P.under (𝓞 k) = v.asIdeal from (ptV k v).ov]
  exact prime_chart_lift e g _ hg

theorem matrix_at_lift (c : Qb ≃ₐ[k] AlgebraicClosure k) (t : Rep k ℓ 2) (g : GaloisGroup k) :
    matrixOf (cohomology c t.toMonoidHom) (liftG c g)⁻¹ = (t g).valᵀ := by
  let s := c.autCongr.symm g
  have he : (s⁻¹).restrictScalars ℚ = (liftG c g)⁻¹ := rfl
  rw [← he,matrixOf_restrictScalars]
  change (((t (c.autCongr s⁻¹))⁻¹).val)ᵀ = _
  rw [map_inv,map_inv,inv_inv,show c.autCongr s = g from c.autCongr.apply_symm_apply g]


theorem Linked.constituent_abel (h : Linked ε r P π ψ) (ll : IsLocalLanglandsData a ε r)
    (hP : Belongs P π) (hi : P.Index d) (hn : (ψ.fin v).N = 0) (hc : CommWeil (ψ.fin v))
    (away : (ℓ : 𝓞 k) ∉ v.asIdeal) (lam : P.E →+* PadicAlgCl ℓ) (t : Rep k ℓ 2)
    (ht : Constituent P.A (fun e => lam (P.toImageField e)) d t)
    (c : Qb ≃ₐ[k] AlgebraicClosure k)
    (U : WeilDeligneRep₂ (ptV k v).k (ptV k v).P ℂ 2) (hr : IsRec (motivic π) v U) :
    ∃ (V : WeilDeligneRep₂ (ptV k v).k (ptV k v).P (PadicAlgCl ℓ) 2)
      (i : ℂ →+* PadicAlgCl ℓ), V.Iso (U.map i) ∧ AbelWD (x := ptV k v) V ∧
      ∀ g : GaloisGroup k, liftG c g ∈ J (ptV k v) ∨
        IsFrob (ptV k v).k (ptV k v).P (liftG c g) →
        ∃ w : (ptV k v).W, w.val = (liftG c g)⁻¹ ∧ (t g).valᵀ = V.ρ w := by
  obtain ⟨V,i,hiso,ha,hV⟩ := h.attached_abel ll hP hi hn hc away lam t ht c U hr
  refine ⟨V,i,hiso,hV,fun g hg => ?_⟩
  rw [← matrix_at_lift c t g]
  exact attached_at (x := ptV k v) ha hV.1 hg

theorem trivial_transfer {x : Pt}
    {V : WeilDeligneRep₂ x.k x.P (PadicAlgCl ℓ) 2}
    {U : WeilDeligneRep₂ x.k x.P ℂ 2} {i : ℂ →+* PadicAlgCl ℓ}
    (his : V.Iso (U.map i)) {X : GL (Fin 2) (PadicAlgCl ℓ)} {w : x.W}
    (h : X.valᵀ = V.ρ w) : X = 1 ↔ U.ρ w = 1 := by
  obtain ⟨Y,_,f⟩ := his
  have e := f w
  change Y.val * V.ρ w = i.mapMatrix (U.ρ w) * Y.val at e
  rw [← h] at e
  constructor
  · intro hx
    have ht : i.mapMatrix (U.ρ w) = i.mapMatrix (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      apply Y.isUnit.mul_left_inj.mp
      rw [← e,hx,Units.val_one,transpose_one,map_one,one_mul,mul_one]
    ext a b
    exact i.injective (congrFun (congrFun ht a) b)
  · intro h1
    have ht : X.valᵀ = 1 := by
      apply Y.isUnit.mul_right_inj.mp
      rw [e,h1,map_one,one_mul,mul_one]
    apply Units.ext
    rw [← transpose_transpose X.val,ht,transpose_one,Units.val_one]

theorem Linked.same_inertia_kernel (h : Linked ε r P π ψ) (ll : IsLocalLanglandsData a ε r)
    (hp : ParallelTwo π) (hω : Trivial π)
    (hP : Belongs P π) (hi : P.Index d) (hn : (ψ.fin v).N = 0) (hc : CommWeil (ψ.fin v))
    (away : (ℓ : 𝓞 k) ∉ v.asIdeal) (lam : P.E →+* PadicAlgCl ℓ) (t : Rep k ℓ 2)
    (ht : Constituent P.A (fun e => lam (P.toImageField e)) d t)
    (lam' : P.E →+* PadicAlgCl ℓ) (t' : Rep k ℓ 2)
    (ht' : Constituent P.A (fun e => lam' (P.toImageField e)) d t')
    (Q : PrimeAbove v) (u : GaloisGroup k)
    (hu : ∀ y : 𝓞 (AlgebraicClosure k), u • y - y ∈ Q.val) : t u = 1 ↔ t' u = 1 := by
  obtain ⟨c,e⟩ := prime_chart Q
  obtain ⟨U,hU,_⟩ := Ramification.matched_parameter (v := v) hp hω hP
  obtain ⟨V,i,hiso,_,f⟩ := h.constituent_abel ll hP hi hn hc away lam t ht c U hU
  obtain ⟨V',i',hiso',_,f'⟩ := h.constituent_abel ll hP hi hn hc away lam' t' ht' c U hU
  have hI := prime_chart_inertia e u hu
  obtain ⟨w,hw,eq⟩ := f u (.inl hI)
  obtain ⟨w',hw',eq'⟩ := f' u (.inl hI)
  have w_eq : w = w' := Subtype.ext (hw.trans hw'.symm)
  subst w'
  exact (trivial_transfer (x := ptV k v) hiso eq).trans
    (trivial_transfer (x := ptV k v) hiso' eq').symm

theorem Linked.comm_tate_aux (h : Linked ε r P π ψ) (ll : IsLocalLanglandsData a ε r)
    (hp : ParallelTwo π) (hω : Trivial π)
    (hP : Belongs P π) (hi : P.Index d) (hn : (ψ.fin v).N = 0) (hc : CommWeil (ψ.fin v))
    (away : (ℓ : 𝓞 k) ∉ v.asIdeal) (lam : P.E →+* PadicAlgCl ℓ) (t : Rep k ℓ 2)
    (ht : Constituent P.A (fun e => lam (P.toImageField e)) d t)
    (Q : PrimeAbove v) (g u : GaloisGroup k)
    (hg : (∀ y : 𝓞 (AlgebraicClosure k), g • y - y ∈ Q.val) ∨
      (∀ y : 𝓞 (AlgebraicClosure k), g • y - y ^ Ideal.absNorm v.asIdeal ∈ Q.val))
    (hu : ∀ y : 𝓞 (AlgebraicClosure k), u • y - y ∈ Q.val) :
    Commute (t g) (t u) ∧ (t u).val.det = 1 := by
  obtain ⟨c,e⟩ := prime_chart Q
  obtain ⟨U,hU,_⟩ := Ramification.matched_parameter (v := v) hp hω hP
  obtain ⟨V,i,hiso,hV,f⟩ := h.constituent_abel ll hP hi hn hc away lam t ht c U hU
  obtain ⟨w,hw,eg⟩ := f g (hg.imp (prime_chart_inertia e g) (prime_chart_frob e g))
  obtain ⟨z,hz,eu⟩ := f u (.inl (prime_chart_inertia e u hu))
  constructor
  · have eq := hV.2 z w
    rw [← eg, ← eu, ← transpose_mul, ← transpose_mul] at eq
    apply Units.ext
    exact Matrix.transpose_injective eq
  · have H := Results.weights_zero_one_iff_abelian_varieties
    have he := ESDeter.det_eq_cyclo ESDeter.finite_chebotarev Frobenius.gln_frobenius
      (H.1.2 k).toCorrespondenceFinite H.2.2.1 hp (ESDeter.trivialCentral_of_isCC hp.2.1 hω)
      hP lam ht u
    have := Q.property.1
    have := Q.property.2
    have ha : (ℓ : 𝓞 (AlgebraicClosure k)) ∉ Q.val := by
      rw [← map_natCast (algebraMap (𝓞 k) (𝓞 (AlgebraicClosure k))),
        ← Ideal.mem_of_liesOver Q.val v.asIdeal]
      exact away
    rw [he]
    change algebraMap ℤ_[ℓ] (PadicAlgCl ℓ)
      (cyclotomicCharacter (AlgebraicClosure k) ℓ u.toRingEquiv).val = _
    rw [ESDeter.cyclotomic_eval Q.val ha u 1 (by simpa using hu),map_natCast,Nat.cast_one]

theorem Linked.comm_tate (h : Linked ε r P π ψ) (ll : IsLocalLanglandsData a ε r)
    (hp : ParallelTwo π) (hω : Trivial π)
    (hP : Belongs P π) (hi : P.Index d) (hn : (ψ.fin v).N = 0) (hc : CommWeil (ψ.fin v))
    (away : (ℓ : 𝓞 k) ∉ v.asIdeal) (lam : P.E →+* PadicAlgCl ℓ) (t : Rep k ℓ 2)
    (ht : Constituent P.A (fun e => lam (P.toImageField e)) d t)
    (Q : PrimeAbove v) (g u : GaloisGroup k)
    (hg : ∀ y : 𝓞 (AlgebraicClosure k), g • y - y ^ Ideal.absNorm v.asIdeal ∈ Q.val)
    (hu : ∀ y : 𝓞 (AlgebraicClosure k), u • y - y ∈ Q.val) :
    Commute (t g) (t u) ∧ (t u).val.det = 1 := by
  exact h.comm_tate_aux ll hp hω hP hi hn hc away lam t ht Q g u (.inr hg) hu

theorem Linked.comm_tate_inertia (h : Linked ε r P π ψ) (ll : IsLocalLanglandsData a ε r)
    (hp : ParallelTwo π) (hω : Trivial π)
    (hP : Belongs P π) (hi : P.Index d) (hn : (ψ.fin v).N = 0) (hc : CommWeil (ψ.fin v))
    (away : (ℓ : 𝓞 k) ∉ v.asIdeal) (lam : P.E →+* PadicAlgCl ℓ) (t : Rep k ℓ 2)
    (ht : Constituent P.A (fun e => lam (P.toImageField e)) d t)
    (Q : PrimeAbove v) (g u : GaloisGroup k)
    (hg : ∀ y : 𝓞 (AlgebraicClosure k), g • y - y ∈ Q.val)
    (hu : ∀ y : 𝓞 (AlgebraicClosure k), u • y - y ∈ Q.val) :
    Commute (t g) (t u) ∧ (t u).val.det = 1 := by
  exact h.comm_tate_aux ll hp hω hP hi hn hc away lam t ht Q g u (.inl hg) hu

end NumberFieldES.Upstream

#print axioms NumberFieldES.Upstream.Linked.comm_tate
#print axioms NumberFieldES.Upstream.Linked.comm_tate_inertia
#print axioms NumberFieldES.Upstream.Linked.same_inertia_kernel
