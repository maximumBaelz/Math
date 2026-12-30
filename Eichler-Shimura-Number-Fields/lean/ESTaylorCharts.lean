import ESTaylorIntegralsB
import ESCuspAdelic

/-!
# Local projective-line count and Taylor's criterion

Embedded integral matrices modulo integral changes of basis classify
the right cosets of the actual local Hecke convolution. We use the same
local coset calculation at the ends and on the harmonic coefficients.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false
open NumberField IsDedekindDomain Matrix
open MainClauses.AbelianCuspForms (Place)
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF)
open RamanujanSelberg (KO blockScalarDiagonal Unif)
open scoped Classical InnerProductSpace
namespace NumberFieldES.Taylor

private theorem orbit_cards {R F I : Type} [CommRing R] [Field F] [Finite I]
    (f : R →+* F) (hf : Function.Injective f) (D : Mat R) (t : GLtwo F)
    (ht : t.val = f.mapMatrix D) (M : I → Mat R)
    (hm : ∀ i, Double D (M i))
    (h : ∀ A, Double D A → ∃! i, ∃ B : GLtwo R, A = M i * B.val) :
    let K := (GeneralLinearGroup.map (n := Fin 2) f).range
    let S := MulAction.orbit K (t : GLtwo F ⧸ K)
    S.Finite ∧ S.ncard = Nat.card I := by
  let e : GLtwo R →* GLtwo F := GeneralLinearGroup.map f
  let K := e.range
  let S := MulAction.orbit K (t : GLtwo F ⧸ K)
  have em (A : GLtwo R) : (e A).val = f.mapMatrix A.val := rfl
  have ex (i : I) : ∃ g : GLtwo F, g.val = f.mapMatrix (M i) ∧
      (QuotientGroup.mk g : GLtwo F ⧸ K) ∈ S := by
    obtain ⟨A,B,hB⟩ := hm i
    refine ⟨e A * t * e B,?_,?_⟩
    · rw [Units.val_mul,Units.val_mul,em,em,ht,hB,map_mul,map_mul]
    · rw [QuotientGroup.mk_mul_of_mem _ (show e B ∈ K from ⟨B,rfl⟩)]
      exact MulAction.mem_orbit_iff.mpr ⟨⟨e A,⟨A,rfl⟩⟩,rfl⟩
  choose g hg hg' using ex
  let r : I → S := fun i => ⟨QuotientGroup.mk (g i),hg' i⟩
  have hinj : Function.Injective r := by
    intro i j hij
    have he : (QuotientGroup.mk (g i) : GLtwo F ⧸ K) = QuotientGroup.mk (g j) :=
      congrArg Subtype.val hij
    obtain ⟨B,hB⟩ := QuotientGroup.eq.mp he
    have hgB : g j = g i * e B := by rw [hB,mul_inv_cancel_left]
    have hM : M j = M i * B.val := by
      have hp := congrArg Units.val hgB
      rw [Units.val_mul,hg,hg,em,← map_mul] at hp
      exact Matrix.map_injective hf hp
    exact (h _ (hm j)).unique (show ∃ B : GLtwo R, M j = M i * B.val from ⟨B,hM⟩)
      (show ∃ B : GLtwo R, M j = M j * B.val from ⟨1,by simp⟩)
  have hsur : Function.Surjective r := by
    rintro ⟨c,hc⟩
    obtain ⟨⟨a,ha⟩,rfl⟩ := MulAction.mem_orbit_iff.mp hc
    obtain ⟨A,rfl⟩ := ha
    have db : Double D (A.val * D) := ⟨A,1,by simp⟩
    obtain ⟨i,⟨B,hB⟩,_⟩ := h _ db
    have he : e A * t = g i * e B := by
      apply Units.ext
      rw [Units.val_mul,Units.val_mul,em,ht,hg,em,← map_mul,← map_mul,hB]
    refine ⟨i,Subtype.ext ?_⟩
    change (QuotientGroup.mk (g i) : GLtwo F ⧸ K) = QuotientGroup.mk (e A * t)
    rw [he,QuotientGroup.mk_mul_of_mem _ (show e B ∈ K from ⟨B,rfl⟩)]
  exact ⟨Set.finite_coe_iff.mp (Finite.of_surjective r hsur),
     (Nat.card_congr (Equiv.ofBijective r ⟨hinj,hsur⟩)).symm⟩

variable {k : Fld} [NumberField k] {N : Ideal (𝓞 k)} {p : Good N} {w : 𝓞 k}

theorem RayGenerator.prime_degree (hw : RayGenerator p w) : PrimeDegree p.val := by
  let v := p.val
  let ϖ : (Vk v)ˣ := Units.mk0 (kv v w.val) ((map_ne_zero _).mpr hw.nonzero)
  have hw0 : w ≠ 0 := by intro h; exact hw.nonzero (by rw [h]; rfl)
  have huv : Unif v ϖ := by
    change Valued.v (kv v w.val) = WithZero.exp (-1 : ℤ)
    rw [show Valued.v (kv v w.val) = v.valuation k w.val from v.valuedAdicCompletion_eq_valuation' w.val]
    change v.valuation k (algebraMap (𝓞 k) k w) = _
    rw [HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity _ hw0,← hw.generates,
      multiplicity_self (FiniteMultiplicity.of_prime_left p.val.prime p.val.ne_bot),Nat.cast_one]
  refine ⟨ϖ,huv,?_⟩
  obtain ⟨l,hl,_,_⟩ := hw.lifts 1 ((Ideal.ne_top_iff_one _).mp p.val.isMaximal.ne_top)
  have h := hw.local_branches l hl
  let D : Mat (Ov v) := !![iv v w,0;0,1]
  let M : Option (Residue p) → Mat (Ov v) := fun i => (branch w l i).map (iv v)
  have hm (i) : Double D (M i) := by
    have he : M i = branch (iv v w) (fun a => iv v (l a)) i := by
      ext a b
      cases i <;> fin_cases a <;> fin_cases b <;> simp [M,branch]
    rw [he]
    exact branch_double _ _ _
  have ht : (blockScalarDiagonal (n := 2) 1 ϖ).val = (jv v).mapMatrix D := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [blockScalarDiagonal,D,RingHom.mapMatrix_apply,ϖ]
    rfl
  have hc := orbit_cards (jv v) (fun x y h => Subtype.ext h) D _ ht M hm
    (fun A => (h A).mp)
  have hj : Nat.card (Option (Residue p)) = 1 + Ideal.absNorm p.val.asIdeal := by
    let _ : Fintype (Residue p) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card,Fintype.card_option,add_comm]
    exact congrArg (1+·) Nat.card_eq_fintype_card.symm
  exact ⟨hc.1,hc.2.trans hj⟩

open RamanujanSelberg (G hecke)
variable {Z D A B Z₁ Z₀ V : Type} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
  [CompleteSpace Z] [AddCommGroup D] [Module ℂ D]
  [AddCommGroup Z₁] [Module ℂ Z₁] [AddCommGroup Z₀] [Module ℂ Z₀]
  [AddCommGroup V] [Module ℂ V] {U : B → Subgroup (𝓞 k)ˣ}
  [∀ b, (U b).FiniteIndex] {T : Ends.ComplexMap U Z₁ Z₀}
  {S : Module.End ℂ Z₁} {θ : Operators N → ℂ}

/-- Taylor's criterion from cochain and harmonic coefficient comparisons.
The source consists of ordinary cocycles and the end charts. There is no
assumption of a compact lift, cohomological Hecke spectrum, or local
conductor bound on any automorphic representation. -/
theorem cusp_from_charts (hw : RayGenerator p w)
    (F : ClosedForms (Operators N) Z D) (r : F.StarRelations)
    (E : Ends.Coordinates T p V) (hc : Ends.Convolution E w S)
    (R : T.Realization F.comparison)
    (hs : ∀ z, R.ordinary (T.classes (S z)) =
      (F.transpose (.inl p)).dualMap (R.ordinary (T.classes z)))
    (M : CoefficientModel F A) {x : Module.Dual ℂ D} (hx : x ≠ 0)
    (he : ∀ i, (F.transpose i).dualMap x = θ i • x)
    (hn : θ (.inl p) ≠ 1 + (Ideal.absNorm p.val.asIdeal : ℂ)) :
    ∃ σ : CF k, Matches N θ σ := by
  obtain ⟨c,hc'⟩ := Ends.compact_lift E hw hc R hs (x := x) (he (.inl p)) hn
  obtain ⟨y,hy,hyx,hθ⟩ := F.simultaneous_lift r.adjoint he (z := c.val) hc'
  have hy0 : y ≠ 0 := fun h => hx (by rw [← hyx,h,map_zero])
  have hd := hw.prime_degree
  obtain ⟨i,hi⟩ := not_forall.mp (mt (M.separate y hy) hy0)
  have ht (v : Good N) (ϖ) (hu : Unif v.val ϖ) (g : G k 2) :
      hecke v.val (blockScalarDiagonal 1 ϖ) (M.coeff i y) g = θ (.inl v) * M.coeff i y g := by
    rw [M.T i y hy v ϖ hu,hθ,map_smul,Pi.smul_apply,smul_eq_mul]
  have hs' (v : Good N) (ϖ) (hu : Unif v.val ϖ) (g : G k 2) :
      hecke v.val (blockScalarDiagonal 2 ϖ) (M.coeff i y) g = θ (.inr v) * M.coeff i y g := by
    rw [M.S i y hy v ϖ hu,hθ,map_smul,Pi.smul_apply,smul_eq_mul]
  have h := M.laws i y hy
  have hφ := h.cusp hi hw hd (ht p) (hs' p) hn
  exact cusp_of_adelic (level_ne_zero p) hφ h.finite h.level h.infinity ht hs'

end NumberFieldES.Taylor
#print axioms NumberFieldES.Taylor.RayGenerator.prime_degree
#print axioms NumberFieldES.Taylor.cusp_from_charts
