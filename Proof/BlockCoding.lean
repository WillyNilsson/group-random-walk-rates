import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Moving corrections across records and bounding the size of the endpoint set.
Technical work by ChatGPT/Codex. Directed by Willy Nilsson.
The transient diagonal example which motivated the argument is due to Claude.
-/
namespace BlockCoding
noncomputable section

section
variable {G A X Y : Type*} [Group G] [AddCommGroup A]

/-- A record may carry both the quotient element and a fully revealed outlier.
The lift has no homomorphism requirement. -/
structure Code (G A X Y : Type*) [Group G] [AddCommGroup A] where
  tag : X → Y
  lift : Y → G
  err : X → A
  ι : A → G
  ρ : Y → (A →+ A)
  zero : ι 0 = 1
  plus : ∀ a b, ι (a + b) = ι a * ι b
  move : ∀ y a, lift y * ι a = ι (ρ y a) * lift y

variable (C : Code G A X Y)

def recd (l : List X) := l.map C.tag

def endpoint (l : List X) :=
  (l.map (fun x => C.ι (C.err x) * C.lift (C.tag x))).prod

def correction : List X → A
  | [] => 0
  | x :: xs => C.err x + C.ρ (C.tag x) (correction xs)

theorem reassemble (l : List X) :
    endpoint C l = C.ι (correction C l) * ((recd C l).map C.lift).prod := by
  induction l with
  | nil => simp [endpoint, recd, correction, C.zero]
  | cons x xs ih =>
    change C.ι (C.err x) * C.lift (C.tag x) * endpoint C xs =
      C.ι (C.err x + C.ρ (C.tag x) (correction C xs)) *
        (C.lift (C.tag x) * ((recd C xs).map C.lift).prod)
    rw [ih, C.plus, mul_assoc (C.ι (C.err x)), ← mul_assoc (C.lift _), C.move]
    simp only [mul_assoc]

theorem same_record (l k : List X) (h : recd C l = recd C k) :
    endpoint C l = endpoint C k ↔ C.ι (correction C l) = C.ι (correction C k) := by
  rw [reassemble, reassemble, h, mul_left_inj]

theorem endpoint_bound [DecidableEq G] (W : Finset (List X))
    (R : Finset (List Y)) (S : Finset A)
    (hr : ∀ l ∈ W, recd C l ∈ R) (hs : ∀ l ∈ W, correction C l ∈ S) :
    (W.image (endpoint C)).card ≤ R.card * S.card := by
  let f : List Y × A → G := fun p => C.ι p.2 * (p.1.map C.lift).prod
  have hh : W.image (endpoint C) ⊆ (R ×ˢ S).image f := by
    intro g hg
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hg
    exact Finset.mem_image.mpr ⟨(recd C l,correction C l),
      Finset.mem_product.mpr ⟨hr l hl,hs l hl⟩,(reassemble C l).symm⟩
  exact (Finset.card_le_card hh).trans (Finset.card_image_le.trans (le_of_eq
    (Finset.card_product R S)))

/-- The list of admissible corrections may depend on the entire record. -/
theorem fibre_bound [DecidableEq G] (W : Finset (List X))
    (R : Finset (List Y)) (S : List Y → Finset A) (b : ℕ)
    (hr : ∀ l ∈ W, recd C l ∈ R)
    (hs : ∀ l ∈ W, correction C l ∈ S (recd C l))
    (hb : ∀ r ∈ R, (S r).card ≤ b) :
    (W.image (endpoint C)).card ≤ R.card * b := by
  let T (r : List Y) := (S r).image (fun a => C.ι a * (r.map C.lift).prod)
  have incl : W.image (endpoint C) ⊆ R.biUnion T := by
    intro g hg
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hg
    exact Finset.mem_biUnion.mpr ⟨recd C l,hr l hl,
      Finset.mem_image.mpr ⟨correction C l,hs l hl,(reassemble C l).symm⟩⟩
  apply (Finset.card_le_card incl).trans
  apply Finset.card_biUnion_le.trans
  simpa using Finset.sum_le_sum (s := R)
    (f := fun r => (T r).card) (g := fun _ => b)
    (fun r hr' => Finset.card_image_le.trans (hb r hr'))

def act : List Y → (A →+ A)
  | [] => AddMonoidHom.id A
  | y :: ys => (C.ρ y).comp (act ys)

theorem concatenate (l k : List X) :
    correction C (l ++ k) = correction C l + act C (recd C l) (correction C k) := by
  induction l with
  | nil => simp [correction,act,recd]
  | cons x xs ih =>
    simp only [List.cons_append, correction, ih, recd, List.map_cons, act, map_add,
      AddMonoidHom.comp_apply, add_assoc]

/-- The later increments enter with the action of the whole recorded prefix. -/
theorem one_more (l : List X) (x : X) :
    correction C (l ++ [x]) = correction C l + act C (recd C l) (C.err x) := by
  simp [concatenate,correction]
end

section
variable {K : Type*} [CommRing K]

/-- Coordinates of an upper triangular block with bottom right entry one.
The raw corner is last. -/
structure Block (K : Type*) where
  a : K
  b : K
  x : K
  y : K
  z : K

def join (f g : Block K) : Block K :=
  ⟨f.a*g.a, f.b*g.b, f.a*g.x+f.x*g.b, f.b*g.y+f.y, f.z+f.a*g.z+f.x*g.y⟩
def clean (f : Block K) : Block K := {f with z := 0}
def run : List (Block K) → Block K
  | [] => ⟨1,1,0,0,0⟩
  | f :: l => join f (run l)
def noise : List (Block K) → K
  | [] => 0
  | f :: l => f.z + f.a * noise l

theorem upper_corner (l : List (Block K)) :
    (run l).a = (run (l.map clean)).a ∧
    (run l).b = (run (l.map clean)).b ∧
    (run l).x = (run (l.map clean)).x ∧
    (run l).y = (run (l.map clean)).y ∧
    (run l).z = (run (l.map clean)).z + noise l := by
  induction l with
  | nil => simp [noise, run]
  | cons f l ih =>
    obtain ⟨ha,hb,hx,hy,hz⟩ := ih
    simp only [List.map_cons,run,join,clean,noise,ha,hb,hx,hy,hz]
    simp only [true_and]
    ring
end
end
section
variable {I B : Type*} [Fintype I] [Fintype B]
open Finset

/-- At each visited site the multiplicity of each retained symbol is sufficient. -/
def Counter (n : I → ℕ) (B : Type*) := (i : I) → B → Fin (n i + 1)

theorem counter_image {S : Type*} [DecidableEq S] (n : I → ℕ)
    (value : Counter n B → S) (W : Finset S)
    (rep : ∀ s ∈ W, ∃ f, value f = s) :
    W.card ≤ ∏ i : I, (n i + 1) ^ Fintype.card B := by
  classical
  unfold Counter at value
  have h : W ⊆ univ.image value := by
    intro s hs
    obtain ⟨f, hf⟩ := rep s hs
    exact mem_image.mpr ⟨f,mem_univ _,hf⟩
  apply (card_le_card h).trans
  apply card_image_le.trans
  rw [card_univ, Fintype.card_pi]
  simp

theorem log_cost (n : I → ℕ) (m : ℕ) (δ : ℝ) (hd : 0 < δ) :
    Real.log (↑(∏ i : I, (n i + 1) ^ m) : ℝ) ≤
      (m : ℝ) * (δ * (↑(∑ i : I, n i) : ℝ) +
        Fintype.card I * (δ - 1 - Real.log δ)) := by
  push_cast
  rw [Real.log_prod (by intros; positivity)]
  simp_rw [Real.log_pow]
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [mul_sum]
  have h : ∀ i : I, Real.log (↑(n i) + 1 : ℝ) ≤
      δ * ↑(n i) + (δ - 1 - Real.log δ) := by
    intro i
    have e := Real.log_le_sub_one_of_pos
      (show 0 < δ * ((n i : ℝ) + 1) by positivity)
    rw [Real.log_mul hd.ne' (by positivity)] at e
    linarith
  apply (sum_le_sum (s := univ) (fun i _ => h i)).trans
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]

end

end BlockCoding
