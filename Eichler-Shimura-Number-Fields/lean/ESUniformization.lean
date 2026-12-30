import ESPointBaseChange
import ESPeriodAction
/-! From split uniformization over a finite extension to potential good reduction. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open NumberField Matrix Module CategoryTheory AlgebraicGeometry MonObj
open MainClauses.AbelianCuspForms
open CharactersWithLocalConditions (Fld Qb)
open scoped Classical TensorProduct
namespace NumberFieldES.Uniformization

open MainClauses.ArithmeticGeometry.AbelGeometry
variable {k : Fld} [NumberField k] {P : Pair k ℂ} {v : Place k}

/-- Pointwise data supplied by split Raynaud uniformization after a finite extension.
One can take U to be the preimage of the geometric ℓ-primary torsion subgroup.
The unramified condition concerns only torsion upstairs, whose image need not
exhaust the torsion downstairs. No action on the periods or rank bound is given. -/
inductive SplitUniformization (P : Pair k ℂ) (v : Place k) : Prop where
  | mk {L : Fld} [NumberField L] [Algebra k L] [FiniteDimensional k L]
      (B : AbelianVariety L) (pr : B.X.left ⟶ P.A.X.left) (w : Place L)
      (bc : IsBaseChange (algebraMap k L) P.A.X B.X pr) (above : w.asIdeal.LiesOver v.asIdeal)
      (ℓ : ℕ) [Fact ℓ.Prime] (away : (ℓ : 𝓞 L) ∉ w.asIdeal)
      (c : Qb ≃ₐ[L] AlgebraicClosure L)
      (U : Type) [AddCommGroup U] (r : ℕ)
      (C : Cover (Points B) U r ℓ)
      (onto : ∀ y : Points B, (∃ m : ℕ, y ^ ℓ ^ m = 1) → ∃ x, C.π x = y)
      (unramified : ∀ x : U, (∃ m : ℕ, (ℓ ^ m : ℕ) • x = 0) → fixed w c (C.π x))
      (lifts : ∀ f : Lie.EndZ P, ∃ (u : B.X ⟶ B.X) (F : Module.End ℤ U),
        u.left ≫ pr = pr ≫ f.val.left ∧ ∀ x : U, C.π (F x) = C.π x ≫ u)

theorem SplitUniformization.toIntegral (h : SplitUniformization P v) : IntegralStage P v := by
  obtain ⟨B,pr,w,bc,above,ℓ,away,c,U,r,C,onto,unram,lifts⟩ := h
  obtain ⟨e,he,hm⟩ := map_baseChange bc
  have hs : ∀ f : Lie.EndZ P, ∃ F : Module.End ℤ U, ∀ x, e (C.π (F x)) = e (C.π x) ≫ f.val := by
    intro f
    obtain ⟨u,F,hu,hF⟩ := lifts f
    exact ⟨F, fun x => by rw [hF,hm _ _ hu]⟩
  obtain ⟨act⟩ := C.period_action (P := P) e he hs
  refine IntegralStage.mk B pr w bc above (Fin r → ℤ) act ?_ ?_
  · obtain ⟨g,hd,⟨inj⟩⟩ := bound_ambient P.A ℓ
    let j : Killed (Points B) ℓ ↪ Killed (Points P.A) ℓ := ⟨
      fun x => ⟨e x.val, by rw [← map_pow,x.property,map_one]⟩,
      fun _ _ eq => Subtype.ext (he (congrArg Subtype.val eq))⟩
    have hb := C.twice_le (j.trans inj)
    have hr : r ≤ g := by omega
    rw [Module.finrank_pi, Fintype.card_fin, hd]
    exact_mod_cast hr
  · intro hz
    rw [Module.finrank_pi,Fintype.card_fin] at hz
    apply good_of_torsion away c
    intro y hy
    obtain ⟨x,rfl⟩ := onto y hy
    obtain ⟨m,hm⟩ := hy
    rw [← C.power] at hm
    obtain ⟨z,hz'⟩ := (C.exact _).mp hm
    have hzz : z = 0 := by
      funext i
      have := i.isLt
      omega
    rw [hzz,map_zero] at hz'
    exact unram x ⟨m,hz'.symm⟩

variable {D : Type} [DivisionRing D] [CharZero D] [Algebra P.E D]

theorem SplitUniformization.potentiallyGood [NumberField P.E]
    (h : SplitUniformization P v) (M : Lie.RationalModel P D)
    (idx : P.Index 2) (dim : topologicalKrullDim P.A.X.left = (2 * finrank ℚ P.E : ℕ)) :
    PotentiallyGoodAt P.A v :=
  potentially_good M idx dim (h.toIntegral.toSemistable M idx)

end NumberFieldES.Uniformization
#print axioms NumberFieldES.Uniformization.SplitUniformization.toIntegral
#print axioms NumberFieldES.Uniformization.SplitUniformization.potentiallyGood
