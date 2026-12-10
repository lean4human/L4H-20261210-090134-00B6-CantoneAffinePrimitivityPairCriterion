import Mathlib

def Cantone48.ClosedIn {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Z A : Set E) : Prop :=
  Z ∩ convexHull ℝ A = A

/-- Corollary 4.6 gives conditions (V1) and (V2) for a nontrivial resolution. -/
def Cantone48.Primitive {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Z : Set E) : Prop :=
  ¬ ∃ S : Set E, S ⊆ Z ∧ S ≠ Z ∧ 1 < S.ncard ∧
    (∀ G : Set E, Cantone48.ClosedIn Z G →
      (∃ s : E, G ∩ S = {s}) → Cantone48.ClosedIn Z (G ∪ S)) ∧
    (∀ H : Set E, Cantone48.ClosedIn Z H →
      Cantone48.ClosedIn Z ((Z \ S) ∪ (H ∩ S)))

def Cantone48.MinimalSupport {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Z : Set E) (r : E) (C : Set E) : Prop :=
  r ∈ Z ∧ C ⊆ Z \ {r} ∧ r ∈ convexHull ℝ C ∧
    ∀ D : Set E, D ⊆ C → D ≠ C → r ∉ convexHull ℝ D

/-- A binary rule fires when replacing a support point fails to contain the root
in the resulting convex hull. -/
def Cantone48.RuleClosed {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Z S : Set E) : Prop :=
  S ⊆ Z ∧
    ∀ (r : E) (C : Set E), Cantone48.MinimalSupport Z r C →
      (r ∈ S → C ⊆ S) ∧
      (∀ s ∈ C, ∀ t ∈ Z, r ∉ convexHull ℝ (insert t (C \ {s})) →
        s ∈ S → t ∈ S → r ∈ S)

def Cantone48.RuleHull {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Z U : Set E) : Set E :=
  {x | ∀ S : Set E, U ⊆ S → Cantone48.RuleClosed Z S → x ∈ S}

def wishpool_target_prop : Prop :=
  ∀ (d : ℕ) (Z : Set (Fin d → ℝ)), Z.Finite → Z.Nonempty →
    (Cantone48.Primitive Z ↔
      ∀ a ∈ Z, ∀ b ∈ Z, a ≠ b →
        Cantone48.RuleHull Z ({a, b} : Set (Fin d → ℝ)) = Z)
