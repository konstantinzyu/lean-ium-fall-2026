/-!
# Seminar 3
Quantifiers, tactics
-/

/- Universal Quantifier -/
variable (α : Type) (P Q : α → Prop)

#check ∀ (x : α), P x
#check ∀ x : α, P x
#check ∀ x, P x
#check ∀ x y : α, P x ∧ Q y
#check ∀ x : α, ∀ y : α, P x ∧ Q y
#check (x : α) → P x

example : (∀ x : α, P x) ∨ (∀ x : α, Q x) → ∀ x : α, P x ∨ Q x  :=
  λ h x ↦ Or.elim h (λ hP ↦ Or.inl (hP x)) (λ hQ ↦ Or.inr (hQ x))

example : (∀ (x : α), P x ∧ Q x) ↔ (∀ x : α, P x) ∧ (∀ x : α, Q x) :=
  sorry

/- Existential Quantifier -/

#check ∃ (x : α), P x
#check Exists P
#print Exists -- ?
#check Exists.intro

/- Why not this?
structure Exists' {α : Type} {P : α → Prop} : Prop where
  intro ::
  a : α
  b : P a
-/

example : (∃ x : α, P x ∧ Q x) → (∃ x : α, P x) ∧ (∃ x : α, Q x) :=
  λ ⟨x, hp, hq⟩ ↦ ⟨⟨x, hp⟩, ⟨x, hq⟩⟩

example : (∃ x, P x ∨ Q x) ↔ (∃ x, P x) ∨ (∃ x, Q x) :=
  sorry


/- Cantor theorem -/

/- 2^α ≃ α → Prop (at least classicaly) -/
theorem cantor (f : α → (α → Prop)) :
  ¬∀ S : α → Prop, ∃ x : α, ∀ y : α, S y ↔ f x y :=
  sorry







/- Classical logic -/

theorem not_exists_not : (¬ ∃ x : α, ¬ P x) → ∀ x : α, P x :=
  λ h x ↦ Or.elim (Classical.em (P x)) id (λ hn ↦ False.elim (h ⟨x, hn⟩))

theorem forall_or_exists_not : (∀ x : α, P x) ∨ (∃ x : α, ¬ P x) :=
  sorry

example (people : Type) (Joe : people) (drinks : people → Prop) :
  ∃ x : people, drinks x → ∀ y : people, drinks y :=
  sorry

/- Tactics -/

variable (p q r : Prop)

/- Intro, exact, apply, assumption -/

theorem ex1 : p → p := by
  intro hp
  exact hp

#print ex1

theorem ex2 : p → q → p := by
  intro hp
  intro hq
  exact hp

#print ex2

theorem ex3 : (p → q) → (q → r) → p → r := by
  intro hpq hqr hp
  exact (hqr (hpq hp))

#print ex3

theorem ex3' : (p → q) → (q → r) → p → r := by
  intro hpq hqr hp
  apply hqr
  apply hpq
  exact hp

#print ex3'

theorem ex4 : (p → (q → r)) → (p → q) → p → r := by
  intro hpqr hpq hp
  apply hpqr
  · exact hp
  · apply hpq
    apply hp

#print ex4

theorem ex5 : p ∧ (q ∨ r) → (p ∧ q) ∨ (p ∧ r) := by
  intro ⟨hp, hqr⟩
  apply Or.elim hqr
  . intro hq
    apply Or.inl
    apply And.intro
    . assumption
    . assumption
  . intro hr
    apply Or.inr
    apply And.intro
    . assumption
    . assumption

#print ex5

example : (p → q) → (¬ q → ¬ p) := by
  intro hpq hnq hp
  apply hnq
  apply hpq
  exact hp

example : p ∧ q ↔ q ∧ p := by
  apply Iff.intro
  · intro ⟨hp, hq⟩
    apply And.intro
    · assumption
    · assumption
  · intro ⟨hq, hp⟩
    apply And.intro
    · assumption
    · assumption

/- cases, constructor, left/right, exists -/

example : p ∨ q → q ∨ p := by
  intro hpq
  cases hpq
  case inl hp =>
    right
    assumption
  case inr =>
    left
    assumption

example : (p ∧ q) ∨ (p ∧ r) → p ∧ (q ∨ r) := by
  intro h
  cases h
  case inl hpq =>
    constructor
    · exact hpq.1
    · left
      apply hpq.2
  case inr hpr =>
    have ⟨hp, hr⟩ := hpr
    constructor
    · assumption
    · right
      assumption

example : p ∨ q → ¬ (¬ p ∧ ¬ q) := by
  intro hpq hnpq
  cases hpq
  case inl hp =>
    apply hnpq.1
    exact hp
  case inr hq =>
    apply hnpq.2
    exact hq





example : (∀ x : α, P x) ∨ (∀ x : α, Q x) → ∀ x : α, P x ∨ Q x  := by
  intro h x
  cases h
  case inl h =>
    left
    apply h
  case inr h =>
    right
    apply h

example : (∃ x : α, P x ∧ Q x) → (∃ x : α, P x) ∧ (∃ x : α, Q x) := by
  intro ⟨x, hP, hQ⟩
  constructor
  · exists x
  · exists x

example : (∀ (x : α), P x ∧ Q x) ↔ (∀ x : α, P x) ∧ (∀ x : α, Q x) := by
  apply Iff.intro
  · intro hpq
    constructor
    · intro x
      exact (hpq x).1
    · intro x
      exact (hpq x).2
  · intro hpq x
    constructor
    · exact hpq.1 x
    · exact hpq.2 x

example : (∃ x, P x ∨ Q x) ↔ (∃ x, P x) ∨ (∃ x, Q x) := by
  apply Iff.intro
  · intro ⟨x, hpq⟩
    cases hpq
    case inl hp =>
      left
      exists x
    case inr hq =>
      right
      exists x
  · intro hpq
    cases hpq
    case inl hxp =>
      have ⟨x, hp⟩ := hxp
      exists x
      left
      apply hp
    case inr hxq =>
      have ⟨x, hq⟩ := hxq
      exists x
      right
      apply hq

/- Tactic combinators -/

example (p q : Prop) (hp : p) : p ∨ q := by
  apply Or.inl; assumption

example (p q : Prop) (hp : p) (hq : q) : p ∧ q :=
  by constructor <;> assumption

example (p q : Prop) (hp : p) : p ∨ q := by
  first | apply Or.inl; assumption | apply Or.inr; assumption

example (p q : Prop) (hq : q) : p ∨ q := by
  first | apply Or.inl; assumption | apply Or.inr; assumption

example (p q r : Prop) (hp : p) (hq : q) (hr : r) : p ∧ q ∧ r := by
  constructor <;> (try constructor) <;> assumption

example (p q r : Prop) (hp : p) (hq : q) (hr : r) :
  p ∧ ((p ∧ q) ∧ r) ∧ (q ∧ r ∧ p) := by
  repeat (any_goals constructor)
  all_goals assumption

example (p q r : Prop) (hp : p) (hq : q) (hr : r) :
  p ∧ ((p ∧ q) ∧ r) ∧ (q ∧ r ∧ p) := by
  repeat (any_goals (first | constructor | assumption))

example (p q r : Prop) (hp : p) :
  (p ∨ q ∨ r) ∧ (q ∨ p ∨ r) ∧ (q ∨ r ∨ p) := by
  apply And.intro <;> (try apply And.intro) <;>
  (first
  | apply Or.inl; assumption
  | apply Or.inr;
    first
    | apply Or.inl; assumption
    | apply Or.inr; assumption)

/- Make your own tactic -/

-- Define a new tactic notation
syntax "triv" : tactic

macro_rules
  | `(tactic| triv) => `(tactic| assumption)

example (h : p) : p := by
  triv

macro_rules
  | `(tactic| triv) => `(tactic| rfl)

example (x : α) : x = x := by
  triv

example (x : α) (h : p) : x = x ∧ p := by
  apply And.intro <;> triv

macro_rules | `(tactic| triv) => `(tactic| constructor <;> triv)

example (x : α) (h : p) : x = x ∧ p := by
  triv

/-!
# Exercises
-/
section hw
  example : ∀ p q : Prop, p ∧ q ↔ ∀ r : Prop, (p → q → r) → r := by
    intro p q
    apply Iff.intro
    · intro ⟨hp, hq⟩ r hpqr
      apply hpqr
      apply hp
      apply hq
    · intro h
      constructor
      · apply h p
        intro hp hq
        apply hp
      · apply h q
        intro hp hq
        apply hq


  example : ∀ p q : Prop, p ∨ q ↔ ∀ r : Prop, (p → r) → (q → r) → r := by
    intro p q
    apply Iff.intro
    · intro hpq r hpr hqr
      cases hpq
      case inl hp =>
        apply hpr
        exact hp
      case inr hq =>
        apply hqr
        exact hq
    · intro h
      apply h (p ∨ q)
      apply Or.inl
      apply Or.inr


  example : (∃ x : α, P x) ↔ ∀ r : Prop, (∀ x : α, P x → r) → r := by
    apply Iff.intro
    · intro ⟨x, hp⟩ r h
      apply h x
      exact hp
    · intro h
      apply h (∃ x : α, P x)
      intro x hp
      exists x


  theorem knaster_tarski
    (R : α → α → Prop)
    (trans : ∀ x y z : α, R x y → R y z → R x z)
    (inf : ∀ P : α → Prop, ∃ m : α,
      (∀ x : α, P x → R m x) ∧
      (∀ z : α, (∀ x : α, P x → R z x) → R z m))
    (f : α → α)
    (mono : ∀ x y : α, R x y → R (f x) (f y)) :
    ∃ p : α, R (f p) p ∧ R p (f p) := by
    let P x := R (f x) x
    have ⟨m, hE, hU⟩ := inf P
    exists m
    have hFmm := by
      apply hU (f m)
      intro x hPx
      apply trans (f m) (f x) x
      apply mono m x
      apply hE x
      apply hPx
      apply hPx
    constructor
    · apply hFmm
    · apply hE (f m)
      apply mono
      exact hFmm

  /-- Explain what this theorem means: --/

  /-
  Это парадокс Жирара, он показывает,
  что вселенная Type не может быть импредикативной
  (в сочетании с импредикативной Prop).

  Пусть
  π сопоставляет всякому X : Type -> Type некоторый тип π X,
  \Lambda сопоставляет
  всякому способу выбрать для каждого типа α объект типа X α (<<функции выбора>>)
  элемент типа π X,
  ε наоборот сопоставляет элементу типа π X такую <<функцию выбора>>.
  β утверждает, что для всяой <<функции выбора>> f (α : Type) -> X α
  всякий предикат P на типе X α
  принимает одинаковые значения на f α и на
  <<функции выбора>> ε (Λ f) α, то есть <<функции выбора>> f и ε (Λ f) <<равны>>.

  -/

  theorem tactic_cantor (f : α → (α → Prop)) :
    ¬∀ S : α → Prop, ∃ x : α, ∀ y : α, S y ↔ f x y := by
    let S x := ¬(f x x)
    intro h
    let ⟨z, hz⟩ := h S
    have Diag := hz z
    have hnf : S z := by
      intro hf
      apply Diag.mpr
      apply hf
      apply hf
    have hf := Diag.mp hnf
    exact hnf hf

  theorem girard
    (π : (Type → Type) → Type)
    (Λ : ∀ {X : Type → Type}, ((α : Type) → X α) → π X)
    (ε : ∀ {X : Type → Type}, π X → (α : Type) → X α)
    (β : ∀ {X : Type → Type} (f : (α : Type) → X α) (α : Type),
      ∀ (P : X α → Prop), P (ε (Λ f) α) ↔ P (f α))
    : False := sorry

/-
let Props (α : Type) := α -> Prop
let U := π Props
let comp (x : U) (y : U) := ε x U y
apply tactic_cantor U comp
intro UProp
let f : (α : Type) -> Props α := sorry
-/

end hw
