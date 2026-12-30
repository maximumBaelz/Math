import ESInertiaCyclic
import ESCyclotomic
import ESCyclic

/-!
# Rational traces of finite cyclic inertia

A generator of the finite quotient gives a primitive root whose sum
with its inverse is a rational trace.
-/

namespace NumberFieldES.GoodReduction
open Matrix

theorem primitive_on_block {A Γ F : Type} [Group A] [Group Γ] [Finite Γ]
    [Field F] [IsAlgClosed F] [CharZero F]
    (T : A →* Γ) (onto : Function.Surjective T) (ρ : A →* GL (Fin 2) F)
    (hk : ∀ g : A, T g = 1 ↔ ρ g = 1)
    (hd : ∀ g : A, (ρ g).val.det = 1)
    (hc : ∀ g s : A, Commute (ρ g) (ρ s)) :
    ∃ (g : A) (ζ : F), orderOf (T g) = Nat.card Γ ∧
      IsPrimitiveRoot ζ (Nat.card Γ) ∧ (ρ g).val.trace = ζ + ζ⁻¹ := by
  classical
  have hcyc : IsCyclic Γ := cyclic_on_block T onto ρ hk hd hc
  choose s hs using onto
  have eqv (x y : A) : T x = T y ↔ ρ x = ρ y := by
    simpa only [map_mul, map_inv, inv_mul_eq_one] using hk (x⁻¹ * y)
  let R : Γ →* Matrix (Fin 2) (Fin 2) F :=
    { toFun := fun x => (ρ (s x)).val
      map_one' := by rw [(hk _).mp (hs 1)]; rfl
      map_mul' := by
        intro x y
        have h : ρ (s (x*y)) = ρ (s x * s y) := (eqv _ _).mp (by rw [map_mul,hs,hs,hs])
        rw [h,map_mul]
        rfl }
  have inj : Function.Injective R := by
    intro x y h
    have e : ρ (s x) = ρ (s y) := Units.ext h
    exact (hs x).symm.trans (((eqv _ _).mpr e).trans (hs y))
  obtain ⟨x,hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Γ)
  obtain ⟨ζ,hζ,ht⟩ := Block.primitive_trace R inj (fun y => hd (s y)) x
  rw [hx] at hζ
  exact ⟨s x,ζ,by rw [hs,hx],hζ,ht⟩

theorem rational_totient_on_block {A Γ F : Type} [Group A] [Group Γ] [Finite Γ]
    [Field F] [IsAlgClosed F] [CharZero F]
    (T : A →* Γ) (onto : Function.Surjective T) (ρ : A →* GL (Fin 2) F)
    (hk : ∀ g : A, T g = 1 ↔ ρ g = 1)
    (hd : ∀ g : A, (ρ g).val.det = 1)
    (hc : ∀ g s : A, Commute (ρ g) (ρ s))
    (ht : ∀ g : A, ∃ q : ℚ, (ρ g).val.trace = algebraMap ℚ F q) :
    (Nat.card Γ).totient ∣ 2 := by
  obtain ⟨g,ζ,_,hζ,h⟩ := primitive_on_block T onto ρ hk hd hc
  obtain ⟨q,hq⟩ := ht g
  simpa using totient_dvd_twice_degree (Nat.card_pos (α := Γ)).ne' hζ (hq.symm.trans h)

theorem rational_orders_on_block {A Γ F : Type} [Group A] [Group Γ] [Finite Γ]
    [Field F] [IsAlgClosed F] [CharZero F]
    (T : A →* Γ) (onto : Function.Surjective T) (ρ : A →* GL (Fin 2) F)
    (hk : ∀ g : A, T g = 1 ↔ ρ g = 1)
    (hd : ∀ g : A, (ρ g).val.det = 1)
    (hc : ∀ g s : A, Commute (ρ g) (ρ s))
    (ht : ∀ g : A, ∃ q : ℚ, (ρ g).val.trace = algebraMap ℚ F q) :
    Nat.card Γ = 1 ∨ Nat.card Γ = 2 ∨ Nat.card Γ = 3 ∨ Nat.card Γ = 4 ∨ Nat.card Γ = 6 :=
  rational_orders (rational_totient_on_block T onto ρ hk hd hc ht)

theorem card_dvd_twelve_on_block {A Γ F : Type} [Group A] [Group Γ] [Finite Γ]
    [Field F] [IsAlgClosed F] [CharZero F]
    (T : A →* Γ) (onto : Function.Surjective T) (ρ : A →* GL (Fin 2) F)
    (hk : ∀ g : A, T g = 1 ↔ ρ g = 1)
    (hd : ∀ g : A, (ρ g).val.det = 1)
    (hc : ∀ g s : A, Commute (ρ g) (ρ s))
    (ht : ∀ g : A, ∃ q : ℚ, (ρ g).val.trace = algebraMap ℚ F q) :
    Nat.card Γ ∣ 12 :=
  rational_order_dvd_twelve (rational_totient_on_block T onto ρ hk hd hc ht)

end NumberFieldES.GoodReduction

#print axioms NumberFieldES.GoodReduction.primitive_on_block
#print axioms NumberFieldES.GoodReduction.rational_orders_on_block
#print axioms NumberFieldES.GoodReduction.card_dvd_twelve_on_block