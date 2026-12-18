import Mathlib
import Target

private lemma closedIn_inter_convexHull {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Z A : Set E) : Cantone48.ClosedIn Z (Z ∩ convexHull ℝ A) := by
  unfold Cantone48.ClosedIn
  apply Set.Subset.antisymm
  · intro x hx
    exact ⟨hx.1, convexHull_min Set.inter_subset_right (convex_convexHull ℝ A) hx.2⟩
  · intro x hx
    exact ⟨hx.1, subset_convexHull ℝ _ hx⟩

private lemma closedIn_inter {E : Type*} [AddCommGroup E] [Module ℝ E]
    {Z A B : Set E} (hA : Cantone48.ClosedIn Z A) (hB : Cantone48.ClosedIn Z B) :
    Cantone48.ClosedIn Z (A ∩ B) := by
  unfold Cantone48.ClosedIn at *
  apply Set.Subset.antisymm
  · intro x hx
    have hxA : x ∈ A := by
      rw [← hA]
      exact ⟨hx.1, convexHull_mono Set.inter_subset_left hx.2⟩
    have hxB : x ∈ B := by
      rw [← hB]
      exact ⟨hx.1, convexHull_mono Set.inter_subset_right hx.2⟩
    exact ⟨hxA, hxB⟩
  · intro x hx
    have hxZ : x ∈ Z := by
      have : x ∈ Z ∩ convexHull ℝ A := by rw [hA]; exact hx.1
      exact this.1
    exact ⟨hxZ, subset_convexHull ℝ _ hx⟩

private lemma closedIn_singleton {E : Type*} [AddCommGroup E] [Module ℝ E]
    {Z : Set E} {t : E} (ht : t ∈ Z) : Cantone48.ClosedIn Z {t} := by
  unfold Cantone48.ClosedIn
  rw [convexHull_singleton]
  ext x
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff, and_iff_right_iff_imp]
  rintro rfl
  exact ht

private lemma ruleClosed_of_v1_v2 {E : Type*} [AddCommGroup E] [Module ℝ E]
    {Z S : Set E} (hSZ : S ⊆ Z)
    (hV1 : ∀ G : Set E, Cantone48.ClosedIn Z G →
      (∃ s : E, G ∩ S = {s}) → Cantone48.ClosedIn Z (G ∪ S))
    (hV2 : ∀ H : Set E, Cantone48.ClosedIn Z H →
      Cantone48.ClosedIn Z ((Z \ S) ∪ (H ∩ S))) :
    Cantone48.RuleClosed Z S := by
  refine ⟨hSZ, fun r C hMin => ⟨?_, ?_⟩⟩
  · intro hrS c hcC
    by_contra hcS
    let H : Set E := Z ∩ convexHull ℝ (C \ {c})
    have hH : Cantone48.ClosedIn Z H := closedIn_inter_convexHull Z (C \ {c})
    have hK : Cantone48.ClosedIn Z ((Z \ S) ∪ (H ∩ S)) := hV2 H hH
    have hCK : C ⊆ (Z \ S) ∪ (H ∩ S) := by
      intro x hxC
      have hxZ : x ∈ Z := (hMin.2.1 hxC).1
      by_cases hxS : x ∈ S
      · right
        refine ⟨⟨hxZ, subset_convexHull ℝ _ ⟨hxC, ?_⟩⟩, hxS⟩
        rintro rfl
        exact hcS hxS
      · left
        exact ⟨hxZ, hxS⟩
    have hrK : r ∈ (Z \ S) ∪ (H ∩ S) := by
      rw [← hK]
      exact ⟨hMin.1, convexHull_mono hCK hMin.2.2.1⟩
    rcases hrK with hrZS | hrHS
    · exact hrZS.2 hrS
    · have hne : C \ {c} ≠ C := by
        intro heq
        have : c ∈ C \ {c} := by rw [heq]; exact hcC
        exact this.2 rfl
      exact hMin.2.2.2 (C \ {c}) Set.sdiff_subset hne hrHS.1.2
  · intro s hsC t htZ hrnot hsS htS
    let G : Set E := Z ∩ convexHull ℝ (insert t (C \ {s}))
    have hG : Cantone48.ClosedIn Z G := closedIn_inter_convexHull Z (insert t (C \ {s}))
    have hM : Cantone48.ClosedIn Z ((Z \ S) ∪ ({t} ∩ S)) := hV2 {t} (closedIn_singleton htZ)
    let G' : Set E := G ∩ ((Z \ S) ∪ ({t} ∩ S))
    have hG' : Cantone48.ClosedIn Z G' := closedIn_inter hG hM
    have hG'S : G' ∩ S = {t} := by
      ext x
      simp only [G', Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨_, hxZS | ⟨rfl, _⟩⟩, hxS⟩
        · exact (hxZS.2 hxS).elim
        · rfl
      · rintro rfl
        refine ⟨⟨⟨htZ, subset_convexHull ℝ _ (Set.mem_insert _ _)⟩, Or.inr ⟨rfl, htS⟩⟩, htS⟩
    have hG'U : Cantone48.ClosedIn Z (G' ∪ S) := hV1 G' hG' ⟨t, hG'S⟩
    have hCG'U : C ⊆ G' ∪ S := by
      intro x hxC
      by_cases hxS : x ∈ S
      · exact Or.inr hxS
      · left
        have hxZ : x ∈ Z := (hMin.2.1 hxC).1
        have hxs : x ≠ s := fun h => hxS (h ▸ hsS)
        have hxG : x ∈ G := ⟨hxZ, subset_convexHull ℝ _ (Set.mem_insert_of_mem t ⟨hxC, hxs⟩)⟩
        exact ⟨hxG, Or.inl ⟨hxZ, hxS⟩⟩
    have hrG'U : r ∈ G' ∪ S := by
      rw [← hG'U]
      exact ⟨hMin.1, convexHull_mono hCG'U hMin.2.2.1⟩
    rcases hrG'U with hrG' | hrS
    · exact (hrnot hrG'.1.2).elim
    · exact hrS

private lemma exists_minimalSupport_subset {E : Type*} [AddCommGroup E] [Module ℝ E]
    {Z : Set E} {r : E} (hrZ : r ∈ Z) :
    ∀ n : ℕ, ∀ A : Set E, A.Finite → A.ncard ≤ n → A ⊆ Z \ {r} → r ∈ convexHull ℝ A →
      ∃ C ⊆ A, Cantone48.MinimalSupport Z r C := by
  intro n
  induction n with
  | zero =>
    intro A hAfin hAncard hAZ hrA
    have hA0 : A.ncard = 0 := Nat.eq_zero_of_le_zero hAncard
    have hAempty : A = ∅ := (Set.ncard_eq_zero hAfin).mp hA0
    rw [hAempty, convexHull_empty] at hrA
    exact hrA.elim
  | succ n ih =>
    intro A hAfin hAncard hAZ hrA
    by_cases hMin : ∀ D : Set E, D ⊆ A → D ≠ A → r ∉ convexHull ℝ D
    · exact ⟨A, Set.Subset.rfl, hrZ, hAZ, hrA, hMin⟩
    · push Not at hMin
      rcases hMin with ⟨D, hDA, hDne, hrD⟩
      have hDssub : D ⊂ A := ssubset_iff_subset_ne.mpr ⟨hDA, hDne⟩
      have hDlt : D.ncard < A.ncard := Set.ncard_lt_ncard hDssub hAfin
      have hDle : D.ncard ≤ n := Nat.lt_succ_iff.mp (lt_of_lt_of_le hDlt hAncard)
      rcases ih D (hAfin.subset hDA) hDle (hDA.trans hAZ) hrD with ⟨C, hCD, hCmin⟩
      exact ⟨C, hCD.trans hDA, hCmin⟩

private lemma v2_of_ruleClosed {E : Type*} [AddCommGroup E] [Module ℝ E]
    {Z S : Set E} (hZfin : Z.Finite) (hRC : Cantone48.RuleClosed Z S) :
    ∀ H : Set E, Cantone48.ClosedIn Z H →
      Cantone48.ClosedIn Z ((Z \ S) ∪ (H ∩ S)) := by
  intro H hH
  let K : Set E := (Z \ S) ∪ (H ∩ S)
  have hKZ : K ⊆ Z := by
    intro x hx
    rcases hx with hxZS | hxHS
    · exact hxZS.1
    · exact hRC.1 hxHS.2
  unfold Cantone48.ClosedIn
  apply Set.Subset.antisymm
  · intro r hr
    by_contra hrK
    have hKsub : K ⊆ Z \ {r} := by
      intro x hx
      refine ⟨hKZ hx, ?_⟩
      rintro rfl
      exact hrK hx
    rcases exists_minimalSupport_subset hr.1 K.ncard K (hZfin.subset hKZ) le_rfl hKsub hr.2 with
      ⟨C, hCK, hCmin⟩
    have hrS : r ∈ S := by
      by_contra hrnS
      exact hrK (Or.inl ⟨hr.1, hrnS⟩)
    have hCS : C ⊆ S := (hRC.2 r C hCmin).1 hrS
    have hCH : C ⊆ H := by
      intro x hxC
      rcases hCK hxC with hxZS | hxHS
      · exact (hxZS.2 (hCS hxC)).elim
      · exact hxHS.1
    have hrH : r ∈ H := by
      rw [← hH]
      exact ⟨hr.1, convexHull_mono hCH hCmin.2.2.1⟩
    exact hrK (Or.inr ⟨hrH, hrS⟩)
  · intro x hx
    exact ⟨hKZ hx, subset_convexHull ℝ _ hx⟩

private lemma v1_of_ruleClosed {E : Type*} [AddCommGroup E] [Module ℝ E]
    {Z S : Set E} (hZfin : Z.Finite) (hRC : Cantone48.RuleClosed Z S) :
    ∀ G : Set E, Cantone48.ClosedIn Z G →
      (∃ s : E, G ∩ S = {s}) → Cantone48.ClosedIn Z (G ∪ S) := by
  intro G hG ⟨s₀, hGS⟩
  have hGZ : G ⊆ Z := by
    intro x hx
    have : x ∈ Z ∩ convexHull ℝ G := by rw [hG]; exact hx
    exact this.1
  have hGUZ : G ∪ S ⊆ Z := Set.union_subset hGZ hRC.1
  have hs₀G : s₀ ∈ G := (Set.mem_inter_iff _ _ _ |>.mp (by rw [hGS]; exact Set.mem_singleton s₀)).1
  have hs₀S : s₀ ∈ S := (Set.mem_inter_iff _ _ _ |>.mp (by rw [hGS]; exact Set.mem_singleton s₀)).2
  have hs₀Z : s₀ ∈ Z := hRC.1 hs₀S
  unfold Cantone48.ClosedIn
  apply Set.Subset.antisymm
  · intro r hr
    by_contra hrGU
    have hrnG : r ∉ G := fun h => hrGU (Or.inl h)
    have hrnS : r ∉ S := fun h => hrGU (Or.inr h)
    have hClaim : ∀ n : ℕ, ∀ C : Set E, C ⊆ G ∪ S → r ∈ convexHull ℝ C →
        (C ∩ (S \ {s₀})).ncard ≤ n → False := by
      intro n
      induction n with
      | zero =>
        intro C hCGU hrC hncard
        have hCfin : (C ∩ (S \ {s₀})).Finite :=
          hZfin.subset (Set.inter_subset_left.trans (hCGU.trans hGUZ))
        have hEmpty : C ∩ (S \ {s₀}) = ∅ :=
          (Set.ncard_eq_zero hCfin).mp (Nat.eq_zero_of_le_zero hncard)
        have hCG : C ⊆ G := by
          intro x hxC
          rcases hCGU hxC with hxG | hxS
          · exact hxG
          · by_cases hxs₀ : x = s₀
            · exact hxs₀ ▸ hs₀G
            · have : x ∈ C ∩ (S \ {s₀}) := ⟨hxC, hxS, hxs₀⟩
              rw [hEmpty] at this
              exact this.elim
        have hrG : r ∈ G := by
          rw [← hG]
          exact ⟨hr.1, convexHull_mono hCG hrC⟩
        exact hrnG hrG
      | succ n ih =>
        intro C hCGU hrC hncard
        have hCZ : C ⊆ Z \ {r} := by
          intro x hx
          refine ⟨hGUZ (hCGU hx), ?_⟩
          rintro rfl
          exact hrGU (hCGU hx)
        have hCfin : C.Finite := hZfin.subset (hCGU.trans hGUZ)
        rcases exists_minimalSupport_subset hr.1 C.ncard C hCfin le_rfl hCZ hrC with
          ⟨C', hC'C, hC'min⟩
        have hC'GU : C' ⊆ G ∪ S := hC'C.trans hCGU
        by_cases hEmpty : C' ∩ (S \ {s₀}) = ∅
        · have h0 : (C' ∩ (S \ {s₀})).ncard ≤ n := by
            rw [hEmpty, Set.ncard_empty]
            exact Nat.zero_le n
          exact ih C' hC'GU hC'min.2.2.1 h0
        · obtain ⟨s, hsC', hsS, hss₀⟩ := Set.nonempty_iff_ne_empty.mpr hEmpty
          have hrIns : r ∈ convexHull ℝ (insert s₀ (C' \ {s})) := by
            by_contra hrnot
            exact hrnS ((hRC.2 r C' hC'min).2 s hsC' s₀ hs₀Z hrnot hsS hs₀S)
          let C'' : Set E := insert s₀ (C' \ {s})
          have hC''GU : C'' ⊆ G ∪ S := by
            intro x hx
            rcases hx with rfl | ⟨hxC', _⟩
            · exact Or.inl hs₀G
            · exact hC'GU hxC'
          have hssub : C'' ∩ (S \ {s₀}) ⊂ C ∩ (S \ {s₀}) := by
            rw [ssubset_iff_subset_ne]
            refine ⟨?_, ?_⟩
            · rintro x ⟨rfl | ⟨hxC', _⟩, hxS, hxs₀⟩
              · exact (hxs₀ rfl).elim
              · exact ⟨hC'C hxC', hxS, hxs₀⟩
            · intro heq
              have hsIn : s ∈ C'' ∩ (S \ {s₀}) := by
                rw [heq]
                exact ⟨hC'C hsC', hsS, hss₀⟩
              rcases hsIn.1 with h1 | ⟨_, h2⟩
              · exact hss₀ h1
              · exact h2 rfl
          have hfinC : (C ∩ (S \ {s₀})).Finite :=
            hZfin.subset (Set.inter_subset_left.trans (hCGU.trans hGUZ))
          have hlt : (C'' ∩ (S \ {s₀})).ncard < (C ∩ (S \ {s₀})).ncard :=
            Set.ncard_lt_ncard hssub hfinC
          exact ih C'' hC''GU hrIns (Nat.lt_succ_iff.mp (lt_of_lt_of_le hlt hncard))
    exact hClaim ((G ∪ S) ∩ (S \ {s₀})).ncard (G ∪ S) Set.Subset.rfl hr.2 le_rfl
  · intro x hx
    exact ⟨hGUZ hx, subset_convexHull ℝ _ hx⟩

private lemma ruleClosed_self {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Z : Set E) : Cantone48.RuleClosed Z Z := by
  refine ⟨Set.Subset.rfl, fun r C hMin => ⟨?_, ?_⟩⟩
  · intro _ x hx
    exact (hMin.2.1 hx).1
  · intro _ _ _ _ _ _ _
    exact hMin.1

private lemma ruleClosed_ruleHull {E : Type*} [AddCommGroup E] [Module ℝ E]
    {Z U : Set E} (hUZ : U ⊆ Z) : Cantone48.RuleClosed Z (Cantone48.RuleHull Z U) := by
  refine ⟨?_, fun r C hMin => ⟨?_, ?_⟩⟩
  · intro x hx
    exact hx Z hUZ (ruleClosed_self Z)
  · intro hr c hc S hUS hS
    exact (hS.2 r C hMin).1 (hr S hUS hS) hc
  · intro s hsC t htZ hrnot hs ht S hUS hS
    exact (hS.2 r C hMin).2 s hsC t htZ hrnot (hs S hUS hS) (ht S hUS hS)

theorem wishpool_solution : wishpool_target_prop := by
  intro d Z hZfin _hZne
  constructor
  · intro hPrim a ha b hb hab
    let S : Set (Fin d → ℝ) := Cantone48.RuleHull Z {a, b}
    have habZ : ({a, b} : Set (Fin d → ℝ)) ⊆ Z := by
      intro x hx
      rcases hx with rfl | rfl
      · exact ha
      · exact hb
    have hRC : Cantone48.RuleClosed Z S := ruleClosed_ruleHull habZ
    have hSZ : S ⊆ Z := hRC.1
    have hSfin : S.Finite := hZfin.subset hSZ
    have haS : a ∈ S := fun T hT _ => hT (Set.mem_insert a {b})
    have hbS : b ∈ S := fun T hT _ => hT (Set.mem_insert_of_mem a (Set.mem_singleton b))
    have h1lt : 1 < S.ncard := (Set.one_lt_ncard hSfin).mpr ⟨a, haS, b, hbS, hab⟩
    by_contra hne
    exact hPrim ⟨S, hSZ, hne, h1lt, v1_of_ruleClosed hZfin hRC, v2_of_ruleClosed hZfin hRC⟩
  · intro hHull
    rintro ⟨S, hSZ, hSne, h1lt, hV1, hV2⟩
    have hSfin : S.Finite := hZfin.subset hSZ
    obtain ⟨a, haS, b, hbS, hab⟩ := (Set.one_lt_ncard hSfin).mp h1lt
    have hRC : Cantone48.RuleClosed Z S := ruleClosed_of_v1_v2 hSZ hV1 hV2
    have hHullSub : Cantone48.RuleHull Z {a, b} ⊆ S := by
      intro x hx
      refine hx S ?_ hRC
      intro y hy
      rcases hy with rfl | rfl
      · exact haS
      · exact hbS
    rw [hHull a (hSZ haS) b (hSZ hbS) hab] at hHullSub
    exact hSne (Set.Subset.antisymm hSZ hHullSub)
