import LieJetsA
open CategoryTheory AlgebraicGeometry MonObj MainClauses.AbelianCuspForms
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
open TrivSqZeroExt
namespace NumberFieldES.Lie
variable (L : Subfield ℂ)

def jetMap (r : ℂ →ₗ[L] ℂ) : jets L →+* jets L where
  toFun x := ⟨(x.val.fst, r x.val.snd), x.property⟩
  map_zero' := by
    apply Subtype.ext
    exact TrivSqZeroExt.ext rfl (map_zero r)
  map_one' := by
    apply Subtype.ext
    exact TrivSqZeroExt.ext rfl (map_zero r)
  map_add' x y := by
    apply Subtype.ext
    exact TrivSqZeroExt.ext rfl (map_add r _ _)
  map_mul' x y := by
    apply Subtype.ext
    apply TrivSqZeroExt.ext
    · rfl
    change r (x.val.fst * y.val.snd + x.val.snd * y.val.fst) =
      x.val.fst * r y.val.snd + r x.val.snd * y.val.fst
    rw [mul_comm x.val.snd, mul_comm (r x.val.snd), map_add]
    exact congrArg₂ (· + ·) (map_smul r (⟨x.val.fst, x.property⟩ : L) y.val.snd)
      (map_smul r (⟨y.val.fst, y.property⟩ : L) x.val.snd)

def times (c : ℂ) : ℂ →ₗ[L] ℂ := (c • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)).restrictScalars L
def project (p : ℂ →ₗ[L] L) : ℂ →ₗ[L] ℂ := (Algebra.linearMap L ℂ).comp p

theorem base_scale (c : ℂ) : scale c ≫ base L = base L ≫ rev (jetMap L (times L c)) := by
  let r := (TrivSqZeroExt.map (R' := ℂ) (c • (LinearMap.id : ℂ →ₗ[ℂ] ℂ))).toRingHom
  change rev r ≫ rev (jets L).subtype = rev (jets L).subtype ≫ rev _
  rw [rev_comp, rev_comp]
  apply congrArg rev
  apply RingHom.ext
  intro x
  change TrivSqZeroExt.map (R' := ℂ) (c • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) x.val =
    (x.val.fst, c * x.val.snd)
  exact TrivSqZeroExt.ext (fst_map _ _) (snd_map _ _)

theorem rev_reduce_scale : rev reduce ≫ scale 0 = rev reduce := by
  let r := (TrivSqZeroExt.map (R' := ℂ) ((0 : ℂ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ))).toRingHom
  change rev reduce ≫ rev r = rev reduce
  rw [rev_comp]
  exact congrArg rev (RingHom.ext fun x => fst_map _ _)

variable {K : Type} [Field K] {P : Pair K ℂ} {τ : K →+* ℂ} {d : ℕ}
    (hK : ∀ a, τ a ∈ L)
def baseRing : K →+* jets L :=
  ((algebraMap ℂ (DualNumber ℂ)).comp τ).codRestrict (jets L) fun a => hK a

abbrev J := specAlong (baseRing L hK)
abbrev JPoint (P : Pair K ℂ) := J L hK ⟶ P.A.X

def incl : Source τ ⟶ J L hK :=
  Over.homMk (base L) (show base L ≫ rev (baseRing L hK) = rev _ by rw [base, rev_comp]; rfl)

def liftMap (r : ℂ →ₗ[L] ℂ) : J L hK ⟶ J L hK :=
  Over.homMk (rev (jetMap L r)) (by
    change rev _ ≫ rev (baseRing L hK) = rev _
    rw [rev_comp]
    apply congrArg rev
    exact RingHom.ext fun x => Subtype.ext (TrivSqZeroExt.ext rfl (map_zero r)))

theorem lift_cancel {a b : JPoint (P := P) L hK}
    (h : incl L hK ≫ a = incl L hK ≫ b) : a = b :=
  Over.OverMorphism.ext (base_cancel L (congrArg Over.Hom.left h))

theorem over_factor (F : Frame P τ d) (x : Fin d → ℂ) :
    ∃ a : JPoint (P := P) L hK, incl L hK ≫ a = F.vec x := by
  let s := specAlong (τ.codRestrict L hK)
  let g : s ⟶ P.A.X := 1
  let u : specAlong τ ⟶ Source τ :=
    Over.homMk (rev reduce) (by change rev _ ≫ rev _ = rev _; rw [rev_comp]; rfl)
  let v : specAlong τ ⟶ s :=
    Over.homMk (rev L.subtype) (by change rev _ ≫ rev _ = rev _; rw [rev_comp]; rfl)
  have h : rev reduce ≫ (F.vec x).left = rev L.subtype ≫ g.left := by
    have h0 := ((F.range_iff (F.vec x)).mp ⟨_, rfl⟩).1
    rw [← rev_reduce_scale, Category.assoc, h0]
    change (u ≫ (1 : Point P τ)).left = (v ≫ (1 : s ⟶ P.A.X)).left
    rw [comp_one, comp_one]
  obtain ⟨a, ha⟩ := factor L (F.vec x).left g.left h
  have hbase : a ≫ P.A.X.hom = (J L hK).hom := by
    apply base_cancel L
    rw [← Category.assoc, ha, Over.w]
    exact (Over.w (incl L hK)).symm
  exact ⟨Over.homMk a hbase, Over.OverMorphism.ext ha⟩


theorem lift_composition (r s : ℂ →ₗ[L] ℂ) :
    liftMap L hK r ≫ liftMap L hK s = liftMap L hK (r.comp s) := by
  apply Over.OverMorphism.ext
  change rev _ ≫ rev _ = rev _
  rw [rev_comp]
  rfl

theorem lift_comm (r : ℂ →ₗ[L] ℂ) (a : L) :
    liftMap L hK r ≫ liftMap L hK (times L a) =
    liftMap L hK (times L a) ≫ liftMap L hK r := by
  rw [lift_composition, lift_composition]
  exact congrArg (liftMap L hK) (LinearMap.ext fun x => map_smul r a x)

theorem project_twice (p : ℂ →ₗ[L] L) (c : ℂ) :
    liftMap L hK (project L p) ≫ liftMap L hK (times L c) ≫ liftMap L hK (project L p) =
    liftMap L hK (times L (p c)) ≫ liftMap L hK (project L p) := by
  rw [lift_composition, lift_composition, lift_composition]
  apply congrArg (liftMap L hK)
  apply LinearMap.ext
  intro z
  change (p (c * ↑(p z)) : ℂ) = (p c : ℂ) * (p z : ℂ)
  rw [mul_comm c, mul_comm (p c : ℂ)]
  exact congrArg Subtype.val (map_smul p (p z) c)

theorem joint {X : Scheme} {u v : S (jets L) ⟶ X} (p : ℂ →ₗ[L] L) (hp : p 1 = 1)
    (h : ∀ c : ℂ, base L ≫ rev (jetMap L (project L p)) ≫ rev (jetMap L (times L c)) ≫ u =
      base L ≫ rev (jetMap L (project L p)) ≫ rev (jetMap L (times L c)) ≫ v) :
    u = v := by
  let w (c : ℂ) := base L ≫ rev (jetMap L (project L p)) ≫ rev (jetMap L (times L c))
  have hw (c : ℂ) : w c ≫ u = w c ≫ v := by simpa only [w, Category.assoc] using h c
  let t : S (DualNumber ℂ) := IsLocalRing.closedPoint (DualNumber ℂ)
  obtain ⟨R, j, hj, z, hz⟩ := Scheme.exists_Spec_apply_eq (u (w 0 t))
  obtain ⟨a, rfl⟩ := affine_factor (jets_sub L) u j (w 0 t) ⟨z, hz⟩
  have he : j z = v (w 0 t) := hz.trans (congrArg (fun a : S (DualNumber ℂ) ⟶ X => a t) (hw 0))
  obtain ⟨b, rfl⟩ := affine_factor (jets_sub L) v j (w 0 t) ⟨z, he⟩
  have h' (c : ℂ) (x : R) :
      ((a x).val.fst, (p (c * (a x).val.snd) : ℂ)) =
      ((b x).val.fst, (p (c * (b x).val.snd) : ℂ)) := by
    have q := hw c
    rw [← Category.assoc, ← Category.assoc, cancel_mono] at q
    dsimp only [w, base] at q
    rw [rev_comp, rev_comp, rev_comp, rev_comp] at q
    exact DFunLike.congr_fun (rev_inj q) x
  have hab : a = b := by
    apply RingHom.ext
    intro x
    apply Subtype.ext
    apply TrivSqZeroExt.ext
    · have ht := congrArg Prod.fst (h' 0 x)
      exact ht
    · apply sub_eq_zero.mp
      by_contra hn
      let c := ((a x).val.snd - (b x).val.snd)⁻¹
      have h0 : p (c * (a x).val.snd) = p (c * (b x).val.snd) :=
        Subtype.ext (congrArg Prod.snd (h' c x))
      have h1 := sub_eq_zero.mpr h0
      rw [← map_sub, ← mul_sub, show c * ((a x).val.snd - (b x).val.snd) = 1 from
        inv_mul_cancel₀ hn, hp] at h1
      exact one_ne_zero h1
  rw [hab]

end NumberFieldES.Lie
#print axioms NumberFieldES.Lie.over_factor
#print axioms NumberFieldES.Lie.joint
