import ArbitraryES

set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section

open NumberField Matrix
open MainClauses.AbelianCuspForms
open MainClauses.ArithmeticGeometry.AbelianModularity
open MainClauses.ArithmeticGeometry.AbelGeometry
open AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂ (GoodReductionAt)
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF satI)
open AutomorphicRepresentation (Fam)
open LocalCorrespondence (WD LF Rec Irr lf EpsilonFactorFunction ArtinMapFamily IsLocalLanglandsData)
open scoped Classical

namespace NumberFieldES.Upstream


variable {x : LF}

/-- Commutativity concerns the represented matrices, not the Weil group itself. -/
def CommWeil (U : WD x 2) : Prop :=
  ∀ u v, U.ρ u * U.ρ v = U.ρ v * U.ρ u

/-- Every eigenspace of every matrix is invariant. In an irreducible
representation they would all be the whole space, forcing scalar action. -/
theorem reducible_of_comm {U : WD x 2} (h : CommWeil U) : ¬ U.Irr := by
  rintro ⟨_, hir⟩
  have hs (u : x.W) : ∃ c : ℂ, ∀ v, U.ρ u *ᵥ v = c • v := by
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (U.ρ u).mulVecLin
    have hinv : ∀ w, ∀ v ∈ Module.End.eigenspace (U.ρ u).mulVecLin c,
        U.ρ w *ᵥ v ∈ Module.End.eigenspace (U.ρ u).mulVecLin c := by
      intro w v hv
      rw [Module.End.mem_eigenspace_iff, mulVecLin_apply] at hv ⊢
      rw [mulVec_mulVec, h u w, ← mulVec_mulVec, hv, mulVec_smul]
    have he := (hir _ hinv).resolve_left hc
    refine ⟨c, ?_⟩
    intro v
    change (U.ρ u).mulVecLin v = c • v
    apply Module.End.mem_eigenspace_iff.mp
    rw [he]
    exact Submodule.mem_top
  let S : Submodule ℂ (Fin 2 → ℂ) := LinearMap.ker (LinearMap.proj 0)
  have hinv : ∀ g, ∀ v ∈ S, U.ρ g *ᵥ v ∈ S := by
    intro g v hv
    obtain ⟨c, hc⟩ := hs g
    rw [hc]
    exact S.smul_mem c hv
  rcases hir S hinv with hS | hS
  · have hv : (![0, 1] : Fin 2 → ℂ) ∈ S := by
      change (![0, 1] : Fin 2 → ℂ) 0 = 0
      rfl
    rw [hS, Submodule.mem_bot] at hv
    simpa using congrFun hv (1 : Fin 2)
  · have hv : (1 : Fin 2 → ℂ) ∈ S := by rw [hS]; exact Submodule.mem_top
    change (1 : ℂ) = 0 at hv
    exact one_ne_zero hv

/-- Commutation descends through an injective intertwiner. -/
theorem comm_intertwiner {U V : WD x 2} (h : CommWeil U)
    (j : Matrix (Fin 2) (Fin 2) ℂ)
    (hinj : Function.Injective j.mulVecLin)
    (hj : ∀ w, U.ρ w * j = j * V.ρ w) : CommWeil V := by
  intro u v
  have he : j * (V.ρ u * V.ρ v) = j * (V.ρ v * V.ρ u) := by
    calc
      _ = U.ρ u * U.ρ v * j := by
        rw [Matrix.mul_assoc (U.ρ u), hj, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hj]
      _ = U.ρ v * U.ρ u * j := by rw [h]
      _ = _ := by
        rw [Matrix.mul_assoc (U.ρ v), hj, ← Matrix.mul_assoc, hj, Matrix.mul_assoc]
  apply Matrix.mulVec_injective
  funext y
  apply hinj
  rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, mulVec_mulVec, he]

/-- Local Langlands converts commutation into exclusion of supercuspidals. -/
theorem not_sc {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec}
    (ll : IsLocalLanglandsData a ε r) (σ : Irr x 2) {U : WD x 2}
    (iso : (r x 2 σ).Iso U) (hc : CommWeil U) : ¬ σ.SC := by
  obtain ⟨X, _, hX⟩ := iso
  have hi : Function.Injective X.val.mulVecLin := by
    intro v w hv
    have h := congrArg ((↑(X⁻¹) : Matrix (Fin 2) (Fin 2) ℂ).mulVec) hv
    simpa only [mulVecLin_apply, mulVec_mulVec, Units.inv_mul, one_mulVec] using h
  exact fun h => reducible_of_comm (comm_intertwiner hc X.val hi hX)
    ((ll.2.2.sc x 2 σ (by decide)).mp h)

/-- If monodromy vanishes, the spanning condition for a single
special block is precisely surjectivity of the initial embedding. -/
theorem not_discrete {U : WD x 2} (hn : U.N = 0) (hc : CommWeil U) (t : ℝ) :
    ¬ U.IsEssentiallyDiscreteParameter t := by
  rintro ⟨⟨m, k, V, hV, hdim, j, hspan, hj⟩, _⟩
  have htop : LinearMap.range j.mulVecLin = ⊤ := by
    apply top_unique
    rw [← hspan]
    refine iSup_le fun i => ?_
    cases i with
    | zero => simp
    | succ i => simp [hn]
  have hs := LinearMap.range_eq_top.mp htop
  have hdim' : 2 ≤ m := by
    simpa using LinearMap.finrank_le_finrank_of_surjective hs
  have hm : m = 2 := by
    rw [Nat.add_mul, Nat.one_mul] at hdim
    omega
  subst m
  have hk : k = 0 := by omega
  subst k
  have hj' : ∀ w, U.ρ w * j = j * V.ρ w := by
    intro w
    simpa [LocalCorrespondence.LF.nrm] using hj w
  exact reducible_of_comm (comm_intertwiner hc j
    (LinearMap.injective_iff_surjective.mpr hs) hj') hV

variable {k : Fld} [NumberField k]

/-- A single family representing the original Hecke system and its matched
pair, with the actual local reduction and local Langlands statements. -/
structure Linked (ε : EpsilonFactorFunction) (r : Rec) (P : Pair k ℂ)
    (π : CF k) (ψ : Fam k 2) : Prop where
  system : ∃ w : WeightForm k, MainClauses.ArithmeticGeometry.AbelianModularity.Same w π ∧
    MainClauses.ArithmeticGeometry.AbelGeometry.Same r w ψ
  belongs : MainClauses.ArithmeticGeometry.Field.Belongs ε r P ψ
  reduction : Reduction P.A ψ
  locals : ∃ rep : AutomorphicRepresentation.Rep k 2,
    rep.Cuspidal ∧ rep.Rec r ψ ∧ ∀ v,
    ∃ σ : Irr (lf v) 2, rep.Loc v σ.π ∧ (r _ 2 σ).Iso (ψ.fin v) ∧
      (σ.SC → ¬ CommWeil (ψ.fin v)) ∧
      ((∃ t, (ψ.fin v).IsEssentiallyDiscreteParameter t) →
        ¬ PotentiallyGoodAt P.A v ∨ ¬ CommWeil (ψ.fin v))

/-- Only the stated upstream clauses are used. The local family is obtained
from the weight form, so local conditions apply to this same Hecke system. -/
theorem link {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec}
    (ll : IsLocalLanglandsData a ε r)
    (forms : MainClauses.ArithmeticGeometry.AbelianModularity.Forms)
    (geom : MainClauses.ArithmeticGeometry.AbelGeometry.Clauses ε r k)
    {P : Pair k ℂ} {π : CF k} (hp : ParallelTwo π) (hb : Belongs P π) :
    ∃ ψ : Fam k 2, Linked ε r P π ψ := by
  obtain ⟨w, hw⟩ := ((forms k).2.1 π).mp (weight_one hp)
  obtain ⟨he, _, hm⟩ := (forms k).2.2 w π hw
  have he' : (2 : ℕ) = w.f.n := hp.1.symm.trans he
  have gf := geom.2.2.2.2
  have hex : ∃ ψ : Fam k 2, MainClauses.ArithmeticGeometry.AbelGeometry.Same r w ψ := by
    rw [he']
    exact gf.family w
  obtain ⟨ψ, hψ⟩ := hex
  have hmatch := (gf.pairs w 2 ψ P hψ).mp ((hm P).mpr hb)
  have red := (geom.2.2.1 P 2 ψ hmatch).1
  refine ⟨ψ, ⟨w, hw, hψ⟩, hmatch, red, ?_⟩
  obtain ⟨rep, hrep, hr⟩ := hmatch.1
  refine ⟨rep, hrep, hr, ?_⟩
  intro v
  obtain ⟨σ, hσ, hi⟩ := hr.1 v
  refine ⟨σ, hσ, hi, fun hsc hc => not_sc ll σ hi hc hsc, ?_⟩
  rintro ⟨t, ht⟩
  by_cases h : PotentiallyGoodAt P.A v
  · exact Or.inr fun hc => not_discrete ((red v).2.mp h) hc t ht
  · exact Or.inl h

/-- Existence of local data and a linked family, with explicit upstream
inputs. The proof uses the local correspondence and the abelian clauses. -/
theorem linked_family (llc : LocalCorrespondence.LLC)
    (forms : MainClauses.ArithmeticGeometry.AbelianModularity.Forms)
    (geom : ∀ a ε r, IsLocalLanglandsData a ε r →
      MainClauses.ArithmeticGeometry.AbelGeometry.Clauses ε r k)
    {P : Pair k ℂ} {π : CF k} (hp : ParallelTwo π) (hb : Belongs P π) :
    ∃ a ε r, IsLocalLanglandsData a ε r ∧ ∃ ψ : Fam k 2, Linked ε r P π ψ := by
  obtain ⟨a, ε, r, hl⟩ := llc.2.2.1
  exact ⟨a, ε, r, hl, link hl forms (geom a ε r hl) hp hb⟩

theorem linked_from_gln {P : Pair k ℂ} {π : CF k}
    (hp : ParallelTwo π) (hb : Belongs P π) :
    ∃ a ε r, IsLocalLanglandsData a ε r ∧ ∃ ψ : Fam k 2, Linked ε r P π ψ := by
  have h := Results.weights_zero_one_iff_abelian_varieties
  exact linked_family Results.words.2.1 h.2.2.1
    (fun a ε r hll => (h.2.1 a ε r hll k).1) hp hb


open MainClauses.ArithmeticGeometry.Place
open LocalCorrespondence.LF (deg)
open scoped Topology

variable {ℓ : ℕ} [Fact ℓ.Prime]
variable {R : Gal(x.Kb/x.K) →* GL (Fin 2) (PadicAlgCl ℓ)}
variable {V : WeilDeligne x (PadicAlgCl ℓ) 2}

private theorem deg_mul (a b : x.W) : deg (a * b) = deg a + deg b := rfl

private theorem deg_zpow (a : x.W) (n : ℤ) : deg (a ^ n) = n * deg a := by
  simp [deg]

private theorem deg_pow_zero {s : x.W} (hs : deg s = 0) (n : ℕ) : deg (s ^ n) = 0 := by
  rw [← zpow_natCast, deg_zpow, hs, mul_zero]

/-- Smoothness on inertia is enough to kill any individual inertia element
by a positive power. This uses the Krull topology in the definition of LF.W. -/
theorem inertia_power (V : WeilDeligne x (PadicAlgCl ℓ) 2)
    {s : x.W} (hs : deg s = 0) : ∃ n : ℕ, 0 < n ∧ V.ρ (s ^ n) = 1 := by
  obtain ⟨U, hu, he⟩ := isOpen_induced_iff.mp V.smooth
  have h1 : (1 : x.W) ∈ {w | V.ρ w = 1} := map_one _
  rw [← he] at h1
  let j : Gal(x.Kb/x.K) → Gal(x.Kb/x.K) × Multiplicative ℤ := fun g => (g, 1)
  have hj : Continuous j := continuous_id.prodMk continuous_const
  have h : j ⁻¹' U ∈ 𝓝 1 := (hu.preimage hj).mem_nhds h1
  obtain ⟨L, hL, hsub⟩ := (krullTopology_mem_nhds_one_iff _ _ _).mp h
  have : CharZero x.K := charZero_of_injective_algebraMap (algebraMap x.F x.K).injective
  have : IsGalois x.K x.Kb := IsGalois.mk
  have hn : L.fixingSubgroup.index ≠ 0 := by
    rw [← L.finrank_eq_fixingSubgroup_index]
    exact Module.finrank_pos.ne'
  obtain ⟨n, hn, _, hsn⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hn s.1.1
  refine ⟨n, hn, ?_⟩
  change s ^ n ∈ {w | V.ρ w = 1}
  rw [← he]
  have he' : (s ^ n : x.W).1 = j (s.1.1 ^ n) := by
    apply Prod.ext
    · simp [j]
    · exact congrArg Multiplicative.ofAdd (deg_pow_zero hs n)
  change (s ^ n : x.W).1 ∈ U
  rw [he']
  exact hsub hsn

private theorem exp_two {K : Type} [Field K] [CharZero K]
    {A : Matrix (Fin 2) (Fin 2) K} (ha : IsNilpotent A) (t : K) :
    IsNilpotent.exp (t • A) = 1 + t • A := by
  have hn : IsNilpotent (Matrix.toLinAlgEquiv' A) := ha.map Matrix.toLinAlgEquiv'
  have h2 : A ^ 2 = 0 := by
    apply Matrix.toLinAlgEquiv'.injective
    rw [map_pow, map_zero]
    simpa [hn.charpoly_eq_X_pow_finrank] using (Matrix.toLinAlgEquiv' A).aeval_self_charpoly
  have h2' : (t • A) ^ 2 = 0 := by rw [smul_pow, h2, smul_zero]
  simp [IsNilpotent.exp_eq_sum h2', Finset.sum_range_succ]

/-- The tame additive parameter can be kept nonzero while killing the
finite inertia action of the Weil representation. -/
private theorem inertia_parameter (V : WeilDeligne x (PadicAlgCl ℓ) 2)
    (t : x.W → PadicAlgCl ℓ)
    (hadd : ∀ a b, deg a = 0 → deg b = 0 → t (a * b) = t a + t b)
    {s : x.W} (hs : deg s = 0) (ht : t s ≠ 0) :
    ∃ u : x.W, deg u = 0 ∧ t u ≠ 0 ∧ V.ρ u = 1 := by
  obtain ⟨n, hn, he⟩ := inertia_power V hs
  have hpow (i : ℕ) : t (s ^ i) = (i : PadicAlgCl ℓ) * t s := by
    induction i with
    | zero =>
      have h := hadd 1 1 rfl rfl
      simp at h
      simpa using h
    | succ i ih =>
      rw [pow_succ, hadd _ _ (deg_pow_zero hs i) hs, ih, Nat.cast_succ, add_mul, one_mul]
  refine ⟨s ^ n, deg_pow_zero hs n, ?_, he⟩
  rw [hpow]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') ht

/-- A local Galois representation with commutative image cannot have
nonzero monodromy. The proof uses the Frobenius relation and the actual
exponential in the Grothendieck prescription. -/
theorem monodromy_zero (h : IsGrothendieck R V)
    (hc : ∀ a b, R a * R b = R b * R a) : V.N = 0 := by
  obtain ⟨Φ, t, hΦ, hadd, _, ⟨s, hs, ht⟩, hR⟩ := h
  obtain ⟨u, hu, htu, hρu⟩ := inertia_parameter V t hadd hs ht
  have ht1 := hadd 1 1 rfl rfl
  simp at ht1
  have hRΦ : (R Φ.1.1).val = V.ρ Φ := by
    simpa [ht1, IsNilpotent.exp_zero] using hR 1 1 rfl
  have hRu : (R u.1.1).val = 1 + t u • V.N := by
    simpa [hρu, exp_two V.nil] using hR 0 u hu
  have he := congrArg Units.val (hc Φ.1.1 u.1.1)
  rw [Units.val_mul, Units.val_mul, hRΦ, hRu, mul_add, add_mul, mul_one, one_mul,
    Matrix.mul_smul, Matrix.smul_mul] at he
  have hs' : V.ρ Φ * V.N = V.N * V.ρ Φ :=
    smul_right_injective _ htu (add_left_cancel he)
  have hq : (x.q : PadicAlgCl ℓ) ≠ 1 := by
    exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm x.v).ne'
  have hrel := V.rel Φ
  rw [hΦ, hs', _root_.zpow_neg_one] at hrel
  have hz : V.N * V.ρ Φ = 0 := by
    by_contra hn
    exact hq (inv_eq_one.mp (smul_left_injective (PadicAlgCl ℓ) hn
      (hrel.symm.trans (one_smul _ _).symm)))
  rw [← hRΦ] at hz
  exact (R Φ.1.1).isUnit.mul_left_inj.mp (hz.trans (zero_mul _).symm)

theorem weil_of_zero (h : IsGrothendieck R V) (hn : V.N = 0) (w : x.W) :
    V.ρ w = (R w.1.1).val := by
  obtain ⟨Φ, t, hΦ, _, _, _, hR⟩ := h
  have hz : deg (Φ ^ deg w * w) = 0 := by
    rw [deg_mul, deg_zpow, hΦ]
    ring
  have he := hR (-deg w) _ hz
  rw [_root_.zpow_neg, inv_mul_cancel_left] at he
  simpa [hn, IsNilpotent.exp_zero] using he.symm

/-- Local Galois commutation passes through the prescribed Weil--Deligne
isomorphism over the complex numbers. -/
theorem wd_comm {U : WD x 2} {i : PadicAlgCl ℓ →+* ℂ}
    (h : IsGrothendieck R V) (hi : V.IsoAfter i 1 U)
    (hc : ∀ a b, R a * R b = R b * R a) :
    U.N = 0 ∧ CommWeil U := by
  have hn := monodromy_zero h hc
  obtain ⟨X, hX, he⟩ := hi
  constructor
  · apply X.isUnit.mul_left_inj.mp
    simpa [hn] using hX
  · intro u v
    have hj (w : x.W) : U.ρ w * X.val = X.val * (R w.1.1).val.map i := by
      simpa [weil_of_zero h hn] using he w
    have hh := congrArg Units.val (hc u.1.1 v.1.1)
    rw [Units.val_mul, Units.val_mul] at hh
    apply X.isUnit.mul_left_inj.mp
    rw [Matrix.mul_assoc, hj, ← Matrix.mul_assoc, hj, Matrix.mul_assoc,
      Matrix.mul_assoc (U.ρ v), hj, ← Matrix.mul_assoc (U.ρ v), hj,
      Matrix.mul_assoc, ← Matrix.map_mul, ← Matrix.map_mul, hh]

open MainClauses.ArithmeticGeometry (dual IsSemisimple IsIrreducible)

private theorem ss_irred {G E : Type} [Group G] [Field E]
    (τ : G →* GL (Fin 2) E) (h : IsIrreducible τ) : IsSemisimple τ := by
  intro W hW
  rcases h.2 W hW with rfl | rfl
  · exact ⟨⊤, fun _ _ _ => Submodule.mem_top, isCompl_bot_top⟩
  · refine ⟨⊥, ?_, isCompl_top_bot⟩
    intro g w hw
    rw [Submodule.mem_bot] at hw ⊢
    simp [hw]

private theorem fam_refl (ψ : Fam k 2) : ψ.Iso ψ := by
  constructor
  · intro v
    exact ⟨1, by simp, fun _ => by simp⟩
  · exact fun τ => ⟨Representation.Equiv.refl _⟩

variable {ε : EpsilonFactorFunction} {r : Rec}
    {P : Pair k ℂ} {π : CF k} {ψ : Fam k 2}

/-- Galois compatibility for the actual dual Tate constituent of the pair.
For a place away from ℓ the comparison uses the Grothendieck formula. -/
theorem Linked.compatible (h : Linked ε r P π ψ)
    (words : MainClauses.ArithmeticGeometry.Place.Words k) (hc : Compatibility r k)
    (ι : PadicAlgCl ℓ ≃+* ℂ) :
    ∃ (d : ℕ) (t : Rep k ℓ 2), Constituent P.A (fun e => ι.symm (P.φ e)) d t ∧
      ∀ (v : IsDedekindDomain.HeightOneSpectrum (𝓞 k)), (ℓ : 𝓞 k) ∉ v.asIdeal →
      ∀ R, IsRestriction (dual t.toMonoidHom) v R →
      ∃ V, IsGrothendieck R V ∧ V.IsoAfter ι.toRingHom 1 (ψ.fin v) := by
  obtain ⟨w, _, hw⟩ := h.system
  obtain ⟨D, _, hD⟩ := h.belongs.2
  obtain ⟨d, ⟨t, ht⟩, _, hs⟩ := hD ℓ ι
  have H := hs t ht
  have hss := ss_irred _ (H.cuspidal.mpr h.belongs.1)
  have hψ := hc ℓ _ ι _ ψ H.geometric.1 hw.1 ((H.matching ψ hw.1).mpr (fam_refl _))
  have hw' := words.2.2 ℓ |>.2 _ _ H.geometric.1.continuous
  refine ⟨d, t, ht, ?_⟩
  intro v hv R hR
  obtain ⟨V, hV⟩ := hw'.away v R hR hv
  exact ⟨V, hV, hψ.semisimple hss v V ⟨R, hR, Or.inl ⟨hv, hV⟩⟩⟩

/-- This local conclusion is phrased on the covariant Tate constituent.
The Weil--Deligne comparison itself is performed on its dual. -/
def PrincipalAt (P : Pair k ℂ) (r : Rec) (ψ : Fam k 2)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 k)) : Prop :=
  PotentiallyGoodAt P.A v ∧ (ψ.fin v).N = 0 ∧ CommWeil (ψ.fin v) ∧
    (∀ σ : Irr (lf v) 2, (r _ 2 σ).Iso (ψ.fin v) → ¬ σ.SC) ∧
    ∀ u, ¬ (ψ.fin v).IsEssentiallyDiscreteParameter u

def HasLocalTest (P : Pair k ℂ) (r : Rec) (ψ : Fam k 2) : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ),
  ∃ (d : ℕ) (t : Rep k ℓ 2), Constituent P.A (fun e => ι.symm (P.φ e)) d t ∧
  ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 k), (ℓ : 𝓞 k) ∉ v.asIdeal →
    (∃ R, IsRestriction t.toMonoidHom v R) ∧
    ∀ R, IsRestriction t.toMonoidHom v R →
      (∀ a b, R a * R b = R b * R a) → PrincipalAt P r ψ v

theorem Linked.local_test {a : ArtinMapFamily} (h : Linked ε r P π ψ)
    (ll : IsLocalLanglandsData a ε r)
    (words : MainClauses.ArithmeticGeometry.Place.Words k) (hc : Compatibility r k) :
    HasLocalTest P r ψ := by
  intro ℓ hℓ ι
  obtain ⟨d, t, ht, hw⟩ := h.compatible words hc ι
  refine ⟨d, t, ht, ?_⟩
  intro v hv
  have hw' := words.2.2 ℓ |>.2 2 t.toMonoidHom t.continuous
  refine ⟨(hw'.restriction v).1, ?_⟩
  intro R hR hcomm
  have hR' : IsRestriction (dual t.toMonoidHom) v (dual R) := by
    obtain ⟨j, hj, he⟩ := hR
    refine ⟨j, hj, fun s g hg => ?_⟩
    exact congrArg (MainClauses.ArithmeticGeometry.inverseTranspose _ _) (he s g hg)
  have hcomm' (a b) : dual R a * dual R b = dual R b * dual R a := by
    change MainClauses.ArithmeticGeometry.inverseTranspose _ _ (R a) *
      MainClauses.ArithmeticGeometry.inverseTranspose _ _ (R b) =
      MainClauses.ArithmeticGeometry.inverseTranspose _ _ (R b) *
      MainClauses.ArithmeticGeometry.inverseTranspose _ _ (R a)
    rw [← map_mul, hcomm, map_mul]
  obtain ⟨V, hV, hi⟩ := hw v hv (dual R) hR'
  obtain ⟨hn, hc⟩ := wd_comm hV hi hcomm'
  exact ⟨(h.reduction v).2.mpr hn, hn, hc, fun σ iso => not_sc ll σ iso hc,
    not_discrete hn hc⟩

theorem local_test_from_gln (hp : ParallelTwo π) (hb : Belongs P π) :
    ∃ a ε r, IsLocalLanglandsData a ε r ∧ ∃ ψ : Fam k 2,
      Linked ε r P π ψ ∧ HasLocalTest P r ψ := by
  obtain ⟨a, ε, r, ll, ψ, h⟩ := linked_from_gln hp hb
  have hw := Results.words.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2 k
  have hc := (Results.galois_to_automorphic a ε r ll k).1.2.1
  exact ⟨a, ε, r, ll, ψ, h, h.local_test ll hw hc⟩

end NumberFieldES.Upstream

#print axioms NumberFieldES.Upstream.inertia_power
#print axioms NumberFieldES.Upstream.monodromy_zero
#print axioms NumberFieldES.Upstream.wd_comm
#print axioms NumberFieldES.Upstream.Linked.local_test
#print axioms NumberFieldES.Upstream.local_test_from_gln

