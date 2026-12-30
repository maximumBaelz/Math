import Diamonds
set_option autoImplicit false
noncomputable section
open Real Set Filter Topology
namespace Fill.Lift.Slash
open UpperHalfPlane Matrix
open scoped MatrixGroups Laplacian ContDiff
variable {M : ℕ} {μ : ℝ}

/-- The residue of the bottom row specifies the diamond. -/
structure Rep (d : (ZMod M)ˣ) (g : SL(2, ℤ)) : Prop where
  c : (g 1 0 : ZMod M) = 0
  dval : (g 1 1 : ZMod M) = (d : ZMod M)

variable {d e : (ZMod M)ˣ} {g h : SL(2, ℤ)}

theorem det_mod (g : SL(2, ℤ)) (M : ℕ) :
    (g 0 0 : ZMod M)*g 1 1 - (g 0 1 : ZMod M)*g 1 0 = 1 := by
  have hh := g.det_coe
  rw [Matrix.det_fin_two] at hh
  simpa using congrArg (fun x : ℤ => (x : ZMod M)) hh

theorem Rep.a (hg : Rep d g) : (g 0 0 : ZMod M) = ↑d⁻¹ := by
  have hd := det_mod g M
  rw [hg.c,mul_zero,sub_zero,hg.dval] at hd
  calc
    (g 0 0 : ZMod M) = g 0 0 * ((d : ZMod M)*↑d⁻¹) := by simp
    _ = _ := by rw [← mul_assoc,hd,one_mul]

theorem rep_of_c {M : ℕ} (g : SL(2,ℤ)) (hg : (M:ℤ) ∣ g 1 0) :
    ∃ d : (ZMod M)ˣ, Rep d g := by
  have hc := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hg
  have hh := det_mod g M
  rw [hc,mul_zero,sub_zero,mul_comm] at hh
  exact ⟨Units.mkOfMulEqOne _ _ hh, hc, rfl⟩

theorem Rep.mul (hg : Rep d g) (hh : Rep e h) : Rep (d*e) (g*h) := by
  constructor <;>
    simp [SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two,
      hg.c,hh.c,hg.dval,hh.dval]

theorem Rep.inv (hg : Rep d g) : Rep d⁻¹ g⁻¹ := by
  constructor <;>
    simp [SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, hg.c, hg.a]

theorem one_rep : Rep (1 : (ZMod M)ˣ) 1 := by constructor <;> simp

theorem gamma_iff : gammaOne M g ↔ Rep (1 : (ZMod M)ˣ) g := by
  simp only [gammaOne, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub,
    Int.cast_one,sub_eq_zero]
  exact ⟨fun hh => ⟨hh.2.1,by simpa using hh.2.2⟩,
    fun hh => ⟨by simpa using hh.a,hh.c,by simpa using hh.dval⟩⟩

theorem Rep.same (hg : Rep d g) (hh : Rep d h) : gammaOne M (g*h⁻¹) := by
  rw [gamma_iff]
  simpa using hg.mul hh.inv

/-- A determinant-one polynomial matrix which reduces to diag(a,b)
    at every modulus where a*b is one. -/
def liftMat (a b : ℤ) : SL(2, ℤ) :=
  ⟨!![a*(2-a*b),a*b-1;1-a*b,b],by simp [det_fin_two]; ring⟩

theorem liftMat_rep {a b : ℤ} (ha : (a : ZMod M) = ↑d⁻¹) (hb : (b : ZMod M) = ↑d) :
    Rep d (liftMat a b) := by
  constructor <;> simp [liftMat,ha,hb]

theorem exists_rep (d : (ZMod M)ˣ) : ∃ g, Rep d g := by
  obtain ⟨a,ha⟩ := ZMod.intCast_surjective (↑d⁻¹ : ZMod M)
  obtain ⟨b,hb⟩ := ZMod.intCast_surjective (d : ZMod M)
  exact ⟨liftMat a b,liftMat_rep ha hb⟩

def repr (d : (ZMod M)ˣ) := (exists_rep d).choose

theorem repr_spec (d : (ZMod M)ˣ) : Rep d (repr d) := (exists_rep d).choose_spec

theorem crt (l : Good M) (a : ZMod M) :
    ∃ b : ℤ, (b : ZMod M) = a ∧ (b : ZMod l.val) = 1 := by
  obtain ⟨x,hx⟩ := ZMod.intCast_surjective ((a-1)*(↑(primeUnit l)⁻¹:ZMod M))
  refine ⟨1+(l.val:ℤ)*x, ?_, ?_⟩
  · have hp : (l.val : ZMod M) = (primeUnit l : ZMod M) :=
      (ZMod.coe_unitOfCoprime _ _).symm
    push_cast
    rw [hx,hp,mul_left_comm, Units.mul_inv, mul_one]
    ring
  · simp

theorem exists_compatible (l : Good M) (d : (ZMod M)ˣ) :
    ∃ g, Rep d g ∧ (g 0 0 : ZMod l.val) = 1 ∧ (g 0 1 : ZMod l.val) = 0 ∧
      (g 1 0 : ZMod l.val) = 0 ∧ (g 1 1 : ZMod l.val) = 1 := by
  obtain ⟨a,ha,ea⟩ := crt l ↑d⁻¹
  obtain ⟨b,hb,eb⟩ := crt l ↑d
  refine ⟨liftMat a b,liftMat_rep ha hb,?_⟩
  simp [liftMat,ea,eb]
  ring

end Fill.Lift.Slash
