import ESTaylorAdaptedCusp

/-!
# The Y₁ double coset on the finite components

We use the last row congruence for U₁. The correction actually satisfies
the stronger principal congruence at every place of the level.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open NumberField IsDedekindDomain Matrix
open CharactersWithLocalConditions (Fld)
open MainClauses.AbelianCuspForms (Place)
open scoped Classical
namespace NumberFieldES.Taylor

variable {k : Fld} [NumberField k] {N : Ideal (𝓞 k)} {p : Good N} {w : 𝓞 k}

/-- Stabilizer of the last row (0,1) in GL₂. -/
def lastRow (R : Type) [CommRing R] : Subgroup (GLtwo R) where
  carrier := {g | ∀ j, g.val 1 j = (1 : Mat R) 1 j}
  one_mem' := fun _ => rfl
  mul_mem' := by
    intro g h hg hh j
    change (g.val * h.val) 1 j = _
    rw [Matrix.mul_apply]
    simp_rw [show ∀ l, g.val 1 l = (1 : Mat R) 1 l from hg]
    rw [← Matrix.mul_apply,one_mul]
    exact hh j
  inv_mem' := by
    intro g hg j
    have he : (g.val * (g⁻¹).val) 1 j = (1 : Mat R) 1 j := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [Matrix.mul_apply] at he
    simp_rw [show ∀ l, g.val 1 l = (1 : Mat R) 1 l from hg] at he
    rw [← Matrix.mul_apply,one_mul] at he
    exact he

def levelAt (N : Ideal (𝓞 k)) (v : Place k) : Subgroup (LocalGL v) :=
  if v.asIdeal ∣ N then
    ((lastRow _).comap (reduceGL N v)).map (embedGL v)
  else (embedGL v).range

def U₁ (N : Ideal (𝓞 k)) : Subgroup (finiteGL k) where
  carrier := {g | ∀ v, g v ∈ levelAt N v}
  one_mem' := fun _ => one_mem _
  mul_mem' := fun hg hh v => mul_mem (hg v) (hh v)
  inv_mem' := fun hg v => inv_mem (hg v)

theorem level_prime (p : Good N) : levelAt N p.val = (embedGL p.val).range := by
  simp only [levelAt,p.property, ↓reduceIte]

theorem concentrated (p : Good N) (A : IntegralGL p.val) :
    Pi.mulSingle p.val (embedGL p.val A) ∈ U₁ N := by
  intro v
  by_cases h : v = p.val
  · subst v
    rw [Pi.mulSingle_eq_same, level_prime]
    exact ⟨A,rfl⟩
  · rw [Pi.mulSingle_eq_of_ne h]
    exact one_mem _

theorem level_of_principal (v : Place k) (B : IntegralGL v)
    (h : v.asIdeal ∣ N → reduceGL N v B = 1) :
    embedGL v B ∈ levelAt N v := by
  rw [levelAt]
  split
  · rename_i hv
    refine ⟨B,?_,rfl⟩
    change reduceGL N v B ∈ lastRow _
    rw [h hv]
    exact one_mem _
  · exact ⟨B,rfl⟩

def RayGenerator.globalGL (hw : RayGenerator p w) (M : Mat (𝓞 k)) (hM : M.det = w) :
    finiteGL k := fun v =>
  GeneralLinearGroup.mkOfDetNeZero (rationalAt M v) (by
    change ((jv v).mapMatrix ((iv v).mapMatrix M)).det ≠ 0
    rw [← RingHom.map_det, ← RingHom.map_det, hM, jv_iv]
    exact (map_ne_zero _).mpr hw.nonzero)

def RayGenerator.packet (hw : RayGenerator p w) (M : Mat (𝓞 k)) (hM : M.det = w) :
    finiteGL k := Pi.mulSingle p.val (hw.globalGL M hM p.val)

def RayGenerator.diag (hw : RayGenerator p w) : finiteGL k :=
  hw.packet !![w,0;0,1] (by simp [det_fin_two])

def InDouble (N : Ideal (𝓞 k)) (D g : finiteGL k) : Prop :=
  ∃ a ∈ U₁ N, ∃ b ∈ U₁ N, g = a * D * b

theorem RayGenerator.fixed_class (hw : RayGenerator p w) {x : finiteGL k}
    (hx : AdaptedCusp p x) (M : Mat (𝓞 k)) (hM : M.det = w)
    (h : ∀ v : Place k, v ≠ p.val → FixesAt N v (x v) M) :
    ∃ u ∈ U₁ N, (hw.globalGL M hM)⁻¹ * x * hw.packet M hM = x * u := by
  let A := hw.globalGL M hM
  let D := hw.packet M hM
  refine ⟨x⁻¹ * (A⁻¹ * x * D),?_,(mul_inv_cancel_left x _).symm⟩
  intro v
  change (x v)⁻¹ * ((A v)⁻¹ * x v * D v) ∈ levelAt N v
  by_cases hv : v = p.val
  · subst v
    have h' : D p.val = A p.val := Pi.mulSingle_eq_same _ _
    rw [hx.atPrime,h',inv_one,one_mul,mul_one,inv_mul_cancel]
    exact one_mem _
  obtain ⟨B,hB,hl⟩ := h v hv
  have he : A v * x v = x v * embedGL v B := Units.ext hB
  have hh : (A v)⁻¹ * x v = x v * (embedGL v B)⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul,← mul_assoc,he,mul_inv_cancel_right]
  have h' : D v = 1 := Pi.mulSingle_eq_of_ne hv _
  rw [h',mul_one,hh,inv_mul_cancel_left]
  exact inv_mem (level_of_principal v B hl)

theorem RayGenerator.diag_val (hw : RayGenerator p w) :
    (hw.diag p.val).val = (!![iv p.val w,0;0,1] : Mat (Ov p.val)).map (jv p.val) := by
  rw [diag,packet,Pi.mulSingle_eq_same]
  change rationalAt !![w,0;0,1] p.val = _
  have he : (!![w,0;0,1] : Mat (𝓞 k)).map (iv p.val) = !![iv p.val w,0;0,1] := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp
  rw [rationalAt,he]

theorem RayGenerator.packet_val (hw : RayGenerator p w) (M : Mat (𝓞 k)) (hM : M.det = w) :
    (hw.packet M hM p.val).val = rationalAt M p.val := by
  rw [packet,Pi.mulSingle_eq_same]
  rfl

theorem RayGenerator.packet_in_double (hw : RayGenerator p w)
    (M : Mat (𝓞 k)) (hM : M.det = w)
    (h : Double !![iv p.val w,0;0,1] (M.map (iv p.val))) :
    InDouble N hw.diag (hw.packet M hM) := by
  obtain ⟨A,B,he⟩ := h
  refine ⟨_,concentrated p A,_,concentrated p B,?_⟩
  funext v
  by_cases hv : v = p.val
  · subst v
    rw [Pi.mul_apply,Pi.mul_apply,Pi.mulSingle_eq_same,Pi.mulSingle_eq_same]
    apply Units.ext
    rw [hw.packet_val, Units.val_mul, Units.val_mul,hw.diag_val, rationalAt,he,
      Matrix.map_mul, Matrix.map_mul]
    rfl
  · simp [diag,packet,hv]

theorem RayGenerator.packet_iff (hw : RayGenerator p w)
    (M : Mat (𝓞 k)) (hM : M.det = w)
    (A : Mat (Ov p.val)) (g : finiteGL k)
    (hp : (g p.val).val = A.map (jv p.val)) (h : ∀ v, v ≠ p.val → g v ∈ levelAt N v) :
    (∃ B : IntegralGL p.val, A = M.map (iv p.val) * B.val) ↔
    ∃ u ∈ U₁ N, g = hw.packet M hM * u := by
  constructor
  · rintro ⟨B,hB⟩
    refine ⟨(hw.packet M hM)⁻¹ * g,?_,(mul_inv_cancel_left _ _).symm⟩
    intro v
    rw [Pi.mul_apply,Pi.inv_apply]
    by_cases hv : v = p.val
    · subst v
      have he : g p.val = hw.packet M hM p.val * embedGL p.val B := by
        apply Units.ext
        rw [hp,hB,Matrix.map_mul,Units.val_mul,hw.packet_val]
        rfl
      rw [he, inv_mul_cancel_left, level_prime]
      exact ⟨B,rfl⟩
    · rw [packet,Pi.mulSingle_eq_of_ne hv,inv_one,one_mul]
      exact h v hv
  · rintro ⟨u,hu,rfl⟩
    have hu' : u p.val ∈ levelAt N p.val := hu _
    rw [level_prime] at hu'
    obtain ⟨B,hB⟩ := hu'
    refine ⟨B,?_⟩
    have inj : Function.Injective (jv p.val) := fun _ _ he => Subtype.ext he
    apply Matrix.map_injective inj
    change A.map (jv p.val) = (M.map (iv p.val) * B.val).map (jv p.val)
    rw [← hp,Pi.mul_apply,← hB,Units.val_mul,hw.packet_val,Matrix.map_mul]
    rfl

theorem RayGenerator.full_packet (hw : RayGenerator p w)
    {M : Option (Residue p) → Mat (𝓞 k)} (hM : ∀ i, (M i).det = w)
    (hL : LocalBranches p w M)
    (hin : ∀ i, Double !![iv p.val w,0;0,1] ((M i).map (iv p.val))) (g : finiteGL k) :
    InDouble N hw.diag g ↔
      ∃! i, ∃ u ∈ U₁ N, g = hw.packet (M i) (hM i) * u := by
  constructor
  · rintro ⟨a,ha,b,hb,rfl⟩
    have ha' : a p.val ∈ levelAt N p.val := ha _
    have hb' : b p.val ∈ levelAt N p.val := hb _
    rw [level_prime] at ha' hb'
    obtain ⟨A,hA⟩ := ha'
    obtain ⟨B,hB⟩ := hb'
    let C := A.val * !![iv p.val w,0;0,1] * B.val
    have hc : ((a * hw.diag * b) p.val).val = C.map (jv p.val) := by
      rw [Pi.mul_apply,Pi.mul_apply,← hA,← hB,Units.val_mul,Units.val_mul,hw.diag_val]
      unfold C
      rw [Matrix.map_mul,Matrix.map_mul]
      rfl
    have h (v : Place k) (hv : v ≠ p.val) :
        (a * hw.diag * b) v ∈ levelAt N v := by
      rw [Pi.mul_apply,Pi.mul_apply,diag,packet,Pi.mulSingle_eq_of_ne hv,mul_one]
      exact mul_mem (ha v) (hb v)
    simp_rw [← hw.packet_iff _ _ C _ hc h]
    exact (hL C).mp ⟨A,B,rfl⟩
  · rintro ⟨i,⟨u,hu,rfl⟩,_⟩
    obtain ⟨a,ha,b,hb,he⟩ := hw.packet_in_double _ (hM i) (hin i)
    exact ⟨a,ha,b*u,mul_mem hb hu, by rw [he,mul_assoc]⟩

theorem RayGenerator.hecke_system (hw : RayGenerator p w) {x : finiteGL k}
    (hx : AdaptedCusp p x) :
    ∃ (e : 𝓞 k) (l : Residue p → 𝓞 k), e ∉ p.val.asIdeal ∧ Realizes p w e x (branch w l) ∧
      (∀ g : finiteGL k, InDouble N hw.diag g ↔
        ∃! i, ∃ u ∈ U₁ N, g = hw.packet (branch w l i) (det_branch w l i) * u) ∧
      ∀ i, ∃ u ∈ U₁ N, (hw.globalGL (branch w l i) (det_branch w l i))⁻¹ * x *
        hw.packet (branch w l i) (det_branch w l i) = x * u := by
  obtain ⟨e,l,he,hr⟩ := hw.realized hx
  refine ⟨e,l,he,hr,hw.full_packet (det_branch w l) hr.2.1 ?_,?_⟩
  · intro i
    have heq : (branch w l i).map (iv p.val) =
        branch (iv p.val w) (fun t => iv p.val (l t)) i := by
      apply Matrix.ext
      intro a b
      cases i <;> fin_cases a <;> fin_cases b <;> simp [branch]
    rw [heq]
    exact branch_double _ _ _
  · exact fun i => hw.fixed_class hx _ (det_branch w l i) (fun v hv => hr.2.2 v hv i)

end NumberFieldES.Taylor
#print axioms NumberFieldES.Taylor.RayGenerator.fixed_class
#print axioms NumberFieldES.Taylor.RayGenerator.full_packet
#print axioms NumberFieldES.Taylor.RayGenerator.hecke_system