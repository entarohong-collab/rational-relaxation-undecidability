import QCube

namespace QCube

variable {C : Type} [Fintype C] {L A R : Type}

def obey {B : Type} (b : B → Bool) (q : Option (B × Bool)) : Prop :=
  ∀ i v, q = some (i,v) → b i = v

structure Request (C L A R : Type) where
  sw : R → L → Option (Bit C × Bool)
  tail : R → Option (C × Bool)
  pair : R → A → Bool
  side : Bool → A → Bool
  split : ∀ a, side false a ≠ side true a

structure Book [DecidableEq C] (u : Request C L A R) where
  main : Bool → Label C
  job : R ↪ Label C
  sw : L → Label C ≃ Label C
  aux : A → Label C ≃ Label C
  sign : L → Label C → Bool
  sep : ∀ s r, main s ≠ job r
  diff : main false ≠ main true
  peak_sw : ∀ l s, (sw l (main s)).val = peak s
  peak_aux : ∀ a s, (aux a (main s)).val = peak (u.side s a)
  gate : ∀ r l, obey (sw l (job r)).val (u.sw r l)
  tail : ∀ r a, obey (fun j => (aux a (job r)).val (.inr j)) (u.tail r)
  pair : ∀ r a b, (aux a (job r)).val (.inl b) = u.pair r a
  same : ∀ a a' i j, (aux a i).val (.inr j) = (aux a' i).val (.inr j)
  nearby : ∀ l b, weight b % 2 = 0 → ∀ v : Bool, ∃ i,
    (∀ s, main s ≠ i) ∧ (∀ r, job r ≠ i) ∧ sign l i = v ∧ nextTo b (sw l i)

end QCube

