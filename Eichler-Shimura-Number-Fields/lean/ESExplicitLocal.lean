import RatC02
import ESLocalTheorem

/-! The additional order five for a quadratic centre. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Module
open scoped TensorProduct
namespace NumberFieldES.Block

variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [CharZero Ω] [Algebra E Ω]

private theorem explicit_pair {a b : ℚ} {A B : E} (ha : a ≠ 0) (hb : b ≠ 0)
    (hA : A ≠ 0) (hB : B ≠ 0)
    (h : ∃ x y z u v w : E, let a' := algebraMap ℚ E a; let b' := algebraMap ℚ E b
          a'*x^2 + b'*y^2 - a'*b'*z^2 = A ∧ a'*u^2 + b'*v^2 - a'*b'*w^2 = B ∧
          a'*x*u + b'*y*v - a'*b'*z*w = 0) :
    Nonempty (E ⊗[ℚ] symbolCSA a b ha hb ≃ₐ[E] symbolCSA A B hA hB) := by
  let a' := algebraMap ℚ E a
  let b' := algebraMap ℚ E b
  obtain ⟨x,y,z,u,v,w,hx,hy,hz⟩ := h
  let i : QuaternionAlgebra E a' 0 b' := ⟨0,x,y,z⟩
  let j : QuaternionAlgebra E a' 0 b' := ⟨0,u,v,w⟩
  let q : QuaternionAlgebra.Basis (QuaternionAlgebra E a' 0 b') A 0 B :=
    { i := i
      j := j
      k := i*j
      i_mul_i := by
        ext <;> simp [i] <;> first | ring1 | linear_combination hx
      j_mul_j := by
        ext <;> simp [j] <;> first | ring1 | linear_combination hy
      i_mul_j := rfl
      j_mul_i := by
        ext <;> simp [i,j] <;> first | ring1 | linear_combination 2 * hz }
  have hi := faithful_quaternion q hA hB
  have hdim : finrank E (QuaternionAlgebra E A 0 B) =
      finrank E (QuaternionAlgebra E a' 0 b') := by
    rw [QuaternionAlgebra.finrank_eq_four, QuaternionAlgebra.finrank_eq_four]
  have hs : Function.Surjective q.liftHom :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
      (f := q.liftHom.toLinearMap)).mp hi
  let e : symbolCSA A B hA hB ≃ₐ[E] extendSymbol E a b ha hb :=
    AlgEquiv.ofBijective q.liftHom ⟨hi,hs⟩
  exact ⟨(extendIso E a b ha hb).trans e.symm⟩

private theorem trace_five {t : E} {ζ : Ω}
    (hζ : IsPrimitiveRoot ζ 5) (ht : algebraMap E Ω t = ζ + ζ⁻¹) : t^2 + t = 1 := by
  have he : ζ^4 + ζ^3 + ζ^2 + ζ + 1 = 0 := by
    apply (mul_eq_zero.mp (show (ζ-1)*(ζ^4 + ζ^3 + ζ^2 + ζ + 1) = 0 by
      linear_combination hζ.pow_eq_one)).resolve_left
    exact sub_ne_zero.mpr (hζ.ne_one (by decide))
  apply (algebraMap E Ω).injective
  rw [map_add, map_pow, ht, map_one]
  have := hζ.ne_zero (by decide)
  field_simp
  linear_combination he

variable {p f c : ℕ}

omit [NumberField E] in
private theorem square_at_five (hp : p = 2 ∨ p = 3)
    (hc : (c = 1 ∧ p ∣ 5) ∨ (c = p ^ f ∧ (p ∣ 5 ∨ 5 ∣ p ^ f + 1))) :
    ∃ d : E, d^2 = c := by
  have hnd : ¬ p ∣ 5 := by rcases hp with rfl | rfl <;> decide
  obtain ⟨rfl,hcase⟩ := hc.resolve_left (fun h => hnd h.2)
  have he := (ZMod.natCast_eq_zero_iff _ _).mpr (hcase.resolve_left hnd)
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow] at he
  have he' := eq_neg_of_add_eq_zero_left he
  have h : (p : ZMod 5)^2 = -1 := by rcases hp with rfl | rfl <;> decide
  rcases Nat.even_or_odd f with hf | hf
  · obtain ⟨k,rfl⟩ := hf
    exact ⟨(p : E)^k, by rw [Nat.cast_pow, pow_add, sq]⟩
  · have hs : ((p : ZMod 5)^f)^2 = -1 := by rw [← pow_mul, mul_comm f 2, pow_mul, h, hf.neg_one_pow]
    rw [he', neg_sq, one_pow] at hs
    exact ((by decide : (1 : ZMod 5) ≠ -1) hs).elim

/-- Over a field containing a primitive fifth-root trace, 5 is already
a square. The identities below give an orthogonal pair for each p. -/
theorem isomorphism_five (hp : p.Prime) (hp' : p ≤ 5)
    (hc : (c = 1 ∧ p ∣ 5) ∨ (c = p ^ f ∧ (p ∣ 5 ∨ 5 ∣ p ^ f + 1)))
    {t : E} {ζ : Ω} (hζ : IsPrimitiveRoot ζ 5) (ht : algebraMap E Ω t = ζ + ζ⁻¹)
    (ha' : t^2 - 4 ≠ 0) (hb' : -(c : E) ≠ 0) {a b : ℚ} (ha : a < 0) (hb : b < 0) :
    Nonempty (E ⊗[ℚ] rationalQuaternion p a b hp ha hb ≃ₐ[E]
      symbolCSA (t^2 - 4) (-(c : E)) ha' hb') := by
  have he := trace_five hζ ht
  apply explicit_pair _ _ ha' hb'
  have hcases : p = 2 ∨ p = 3 ∨ p = 5 := by
    have hn : p ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hp)
    have := hp.two_le
    omega
  rcases hcases with rfl | rfl | rfl
  · obtain ⟨d,hd⟩ := square_at_five (E := E) (Or.inl rfl) hc
    refine ⟨0,1+t,1,d,0,0,?_⟩
    norm_num [rationalPresentation]
    constructor
    · linear_combination -2 * he
    · linear_combination hd
  · obtain ⟨d,hd⟩ := square_at_five (E := E) (Or.inr rfl) hc
    refine ⟨(2+t)/3,0,2/3,0,d,0,?_⟩
    norm_num [rationalPresentation]
    constructor
    · linear_combination -4/3 * he
    · linear_combination hd
  · have hs : (2*t+1)^2 = 5 := by linear_combination 4 * he
    have hd : ∃ d : E, d^2 = c := by
      rcases hc with ⟨rfl,_⟩ | ⟨rfl,_⟩
      · exact ⟨1, by simp⟩
      · exact ⟨(2*t+1)^f, by rw [← pow_mul, mul_comm f 2, pow_mul, hs, Nat.cast_pow, Nat.cast_ofNat]⟩
    obtain ⟨d,hd⟩ := hd
    refine ⟨(2+t)/3,0,(2/3)*((2*t+1)/5),0,d*((2*t+1)/5),0,?_⟩
    norm_num [rationalPresentation]
    constructor
    · linear_combination -4/3 * he - (4/15) * hs
    · linear_combination (d^2/5) * hs + hd


theorem comparison_five (hp : p.Prime) (hp' : p ≤ 5) {a b : ℚ} (ha : a < 0) (hb : b < 0)
    (hdeg : finrank ℚ E ≤ 2 ∨ p^f = 4 ∨ p^f = 5 ∨ p^f = 9) :
    Comparison E Ω (rationalQuaternion p a b hp ha hb) p f := by
  intro n c t ζ hn hshape hc hζ ht ha' hb'
  refine ⟨symbolCSA (t^2 - 4) (-(c : E)) ha' hb', ?_, IsBrauerEquivalent.refl _⟩
  have hle : n ≤ 5 := by
    rcases hshape with hprime | rfl
    · rcases hdeg with hdeg | hq
      · have hd := GoodReduction.totient_dvd_twice_degree (by omega : n ≠ 0) hζ ht
        rw [Nat.totient_prime hprime] at hd
        have hpos : 0 < finrank ℚ E := finrank_pos
        have := Nat.le_of_dvd (by omega : 0 < 2 * finrank ℚ E) hd
        omega
      · have hd : p ∣ n ∨ n ∣ p^f + 1 := hc.elim (fun h => Or.inl h.2) (fun h => h.2)
        rcases hd with hd | hd
        · rw [← (Nat.prime_dvd_prime_iff_eq hp hprime).mp hd]
          exact hp'
        rcases hq with hq | hq | hq
        · rw [hq] at hd
          exact Nat.le_of_dvd (by decide) hd
        · rw [hq] at hd
          rcases hprime.dvd_mul.mp (show n ∣ 2*3 from hd) with h | h
          · have := Nat.le_of_dvd (by decide : 0<2) h; omega
          · have := Nat.le_of_dvd (by decide : 0<3) h; omega
        · rw [hq] at hd
          rcases hprime.dvd_mul.mp (show n ∣ 2*5 from hd) with h | h
          · have := Nat.le_of_dvd (by decide : 0<2) h; omega
          · exact Nat.le_of_dvd (by decide) h
    · decide
  by_cases h5 : n = 5
  · subst n
    exact isomorphism_five hp hp' hc hζ ht ha' hb' ha hb
  · exact (rationalPresentation_model p a b).isomorphism hp (by omega) hc hζ ht ha' hb'

end NumberFieldES.Block
end
#print axioms NumberFieldES.Block.comparison_five
#print axioms NumberFieldES.Block.isomorphism_five


/-!
# Local theorem for an explicit rational quaternion presentation

The local representation and good reduction arguments use the finite
inertia model from ESLocalTheorem. Here quaternion comparison is by a
direct basis change, so no reciprocity map or local invariant is supplied.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open Module NumberField ESFrobenius NumberFieldES.GoodReduction

namespace NumberFieldES.Block

variable {E Ω D S R Γ : Type} [Field E] [NumberField E] [Field Ω] [CharZero Ω]
    [IsAlgClosed Ω] [Algebra E Ω] [Group Γ] [Finite Γ]
    [Ring D] [Algebra ℚ D] [Algebra E D] [FiniteDimensional ℚ D] [IsScalarTower ℚ E D]
    [Ring S] [Algebra ℚ S] [Ring R] [Nontrivial R] [Algebra E R] [Algebra ℚ R]

variable {F : Type} [Field F] [CharZero F] [TopologicalSpace Ω] [T2Space Ω]
    [TopologicalSpace Γ] [DiscreteTopology Γ]
    {a b : ℚ} {p f : ℕ}

variable {M : Type*} [Monoid M]

theorem smallOrders_residue (d : ℕ) (hp : p.Prime)
    (hq : p^f = 2 ∨ p^f = 3 ∨ p^f = 8) : SmallOrders d p f := by
  have hf : f ≠ 0 := by intro he; simp [he] at hq
  have hd := dvd_pow_self p hf
  intro n hn h5 _
  rcases hq with h | h | h
  · rw [h] at hd ⊢
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    exact ⟨by omega, Nat.not_dvd_of_pos_of_lt (by decide) (by omega)⟩
  · rw [h] at hd ⊢
    have := Nat.le_of_dvd (by decide : 0 < 3) hd
    exact ⟨by omega, Nat.not_dvd_of_pos_of_lt (by decide) (by omega)⟩
  · rw [h] at hd ⊢
    have hp2 := hp.dvd_of_dvd_pow (show p ∣ 2^3 from hd)
    have := Nat.le_of_dvd (by decide : 0 < 2) hp2
    refine ⟨by omega, fun h9 => ?_⟩
    have h3 := hn.dvd_of_dvd_pow (show n ∣ 3^2 from h9)
    exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega) h3

omit [IsAlgClosed Ω] [TopologicalSpace Ω] [T2Space Ω] in
theorem explicit_comparison (hp : p.Prime) (ha : a < 0) (hb : b < 0)
    (hc : finrank ℚ E = 1 ∨ (p^f = 2 ∨ p^f = 3 ∨ p^f = 8) ∨
      (p ≤ 5 ∧ (finrank ℚ E ≤ 2 ∨ p^f = 4 ∨ p^f = 5 ∨ p^f = 9))) :
    Comparison E Ω (rationalQuaternion p a b hp ha hb) p f := by
  rcases hc with he | hq | ⟨hp', hd⟩
  · exact rationalQuaternion_comparison hp ha hb he
  · exact (rationalPresentation_model p a b).comparison hp (smallOrders_residue _ hp hq)
  · exact comparison_five hp hp' ha hb hd

/-- Theorem 3 over every rational centre, over quadratic centres at
p ≤ 5, and over arbitrary centres for residue field sizes 2, 3, 4, 5, 8, 9. The coefficients a,b specify the Tate
model in the unobstructed congruence class p ≡ 1 mod 12. -/
theorem Fibre.theorem3_explicit (hp : p.Prime) (ha : a < 0) (hb : b < 0)
    (A : Fibre E Ω D S R Γ (rationalQuaternion p a b hp ha hb) (p ^ f))
    (hc : finrank ℚ E = 1 ∨ (p^f = 2 ∨ p^f = 3 ∨ p^f = 8) ∨
      (p ≤ 5 ∧ (finrank ℚ E ≤ 2 ∨ p^f = 4 ∨ p^f = 5 ∨ p^f = 9)))
    (π : AbsGal F →* profiniteZ.{0}) (hπ : Continuous π)
    (ρ : AbsGal F →* Mat Ω) (hρc : Continuous ρ)
    (w : π.ker →* Γ) (hw : Function.Surjective w)
    (hwρ : ∀ x : π.ker, ρ x = A.r (A.X (w x)))
    (J : AbsGal F) (hJ : π J = arithmetic) (hj : ρ J = A.r A.j)
    (P : Subgroup Γ) [P.Normal] (hP : IsPGroup p P) [IsCyclic (Γ ⧸ P)]
    (htame : ∀ x : π.ker, QuotientGroup.mk' P (w (MulAut.conjNormal J x)) =
      (QuotientGroup.mk' P (w x)) ^ (p ^ f))
    (V : AbsGal F →* M) (hV : ∀ g ∈ π.ker, V g = 1 ↔ ρ g = 1)
    (Good : Extension F → Prop) (hnos : LocalReductionCriterion π.ker V Good) :
    (∀ g h, Commute (V g) (V h)) ∧
      Nonempty (inertiaImage π V ≃* Γ) ∧ IsCyclic (inertiaImage π V) ∧
      Nat.card (inertiaImage π V) = Nat.card Γ ∧
      IsCyclic Γ ∧ ordCompl[p] (Nat.card Γ) ∣ p ^ f - 1 ∧
      Nonempty (maximalRealSubfield (CyclotomicField (Nat.card Γ) ℚ) →+* E) ∧
      ∃ L : Extension F, CyclicField L ∧ Nonempty (Gal(L/F) ≃* Γ) ∧
        finrank F L = Nat.card Γ ∧ inertia_surjects π.ker L ∧
        L ⊓ IntermediateField.fixedField π.ker = ⊥ ∧
        π.ker ⊓ L.fixingSubgroup = inertiaKernel π V ∧ Good L := by
  let τ := A.r.toMonoidHom.comp A.X
  have ht : Function.Injective τ := (faithful_base A.r A.base).comp A.inj
  have hsπ := surjective_of_frobenius π hπ J hJ
  obtain ⟨s, hres, _, hτ, hconj⟩ :=
    exact_of_inertia_model π hsπ ρ w hw τ ht hwρ
  have hdisc : TotallyDisconnectedSpace (inertiaQuotient π ρ) :=
    inertiaQuotient_disconnected π hπ ρ (inertiaKernel_closed π hπ ρ hρc) s hres
  have hsc : Continuous s.rightHom := hres.symm ▸ continuous_residue π hπ ρ
  have him : π.ker = (s.rightHom.comp (project π ρ)).ker := by
    rw [hres]
    rfl
  have hJ' : s.rightHom (project π ρ J) = arithmetic := by rw [hres, residue_project, hJ]
  have hi : Function.Injective ((descended π ρ).comp s.inl) := by
    intro x y h
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hτ, hτ] at h
    exact ht h
  have hdet : ∀ x, (descended π ρ (s.inl x)).det = 1 := by
    intro x
    rw [hτ]
    exact A.det x
  have htame' : ∀ x, QuotientGroup.mk' P (s.conjAct (project π ρ J) x) =
      (QuotientGroup.mk' P x) ^ (p ^ f) := by
    intro x
    obtain ⟨x, rfl⟩ := hw x
    rw [hconj]
    exact htame x
  have comparison := explicit_comparison (Ω := Ω) hp ha hb hc
  have h4 := A.inertia_obstruction hp comparison
  have h4j := A.frobenius_group hp comparison s (project π ρ J) (descended π ρ) hτ hj
  obtain ⟨hcyc, hd, hab, _, _, L, hL, hGal, hdeg, hsurj, hint, hker, _, _, hunr⟩ :=
    local_field_theorem s hsc (project π ρ) QuotientGroup.continuous_mk
      (QuotientGroup.mk'_surjective _) π.ker him _ hJ' hp _ hi hdet P hP htame' h4 h4j
  rw [project, QuotientGroup.ker_mk'] at hker
  have hk : inertiaKernel π ρ = inertiaKernel π V := by
    ext g
    rw [Subgroup.mem_inf, Subgroup.mem_inf, MonoidHom.mem_ker (f := ρ),
      MonoidHom.mem_ker (f := V)]
    exact and_congr_right fun hg => (hV g hg).symm
  have hle : inertiaKernel π ρ ≤ V.ker := by
    rw [hk]
    exact inf_le_right
  let W := QuotientGroup.lift (inertiaKernel π ρ) V hle
  have hcomm (g h : AbsGal F) : Commute (V g) (V h) :=
    (show Commute (project π ρ g) (project π ρ h) from isMulCommutative_iff.mp hab _ _).map W
  have hwV (x : π.ker) : w x = 1 ↔ V x = 1 := by
    rw [hV x x.property, hwρ]
    have hi := (faithful_base A.r A.base).comp A.inj
    exact ⟨fun e => by rw [e, map_one, map_one], fun e => hi (by simpa using e)⟩
  obtain ⟨e⟩ := inertia_image_equiv π V w hw hwV
  have hgood : Good L := (hnos L hL.1).mpr fun g hg hfix =>
    (hV g hg).mpr (hunr g hg hfix)
  exact ⟨hcomm, ⟨e⟩, e.isCyclic.mpr hcyc, Nat.card_congr e.toEquiv, hcyc, hd,
    A.real_embedding, L, hL, hGal, hdeg, hsurj, hint, hker.trans hk, hgood⟩


end NumberFieldES.Block
#print axioms NumberFieldES.Block.explicit_comparison
#print axioms NumberFieldES.Block.Fibre.theorem3_explicit
