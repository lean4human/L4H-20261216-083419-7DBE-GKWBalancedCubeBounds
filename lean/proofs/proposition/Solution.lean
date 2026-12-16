import Target

open scoped Classical

/-- Flipping one coordinate of a binary point. -/
def gkwFlip {d : ℕ} (v : GKWPoint 2 d) (i : Fin d) : GKWPoint 2 d :=
  Function.update v i (v i + 1)

lemma fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma fin2_add_one_ne (x : Fin 2) : x + 1 ≠ x := by
  rcases fin2_cases x with h | h <;> subst h <;> decide

lemma fin2_val_add (x : Fin 2) : ((x + 1).val + x.val) % 2 = 1 := by
  rcases fin2_cases x with h | h <;> subst h <;> decide

lemma gkwFlip_same {d : ℕ} (v : GKWPoint 2 d) (i : Fin d) :
    gkwFlip v i i = v i + 1 := by
  simp [gkwFlip]

lemma gkwFlip_ne {d : ℕ} (v : GKWPoint 2 d) {i j : Fin d} (h : j ≠ i) :
    gkwFlip v i j = v j := by
  simp [gkwFlip, h]

lemma gkwFlip_ne' {d : ℕ} (v : GKWPoint 2 d) (i : Fin d) : gkwFlip v i ≠ v := by
  intro h
  have := congrFun h i
  rw [gkwFlip_same] at this
  exact fin2_add_one_ne (v i) this

/-- The parity classes of two points differ exactly when they disagree in an odd
number of coordinates. -/
lemma gkwSide_add {d : ℕ} (x y : GKWPoint 2 d) :
    (gkwSide x + gkwSide y) % 2 =
      (Finset.univ.filter fun i => x i ≠ y i).card % 2 := by
  classical
  have h1 : (gkwSide x + gkwSide y) % 2
      = ((∑ i, (x i).val) + (∑ i, (y i).val)) % 2 := by
    unfold gkwSide
    omega
  have h2 : ((∑ i, (x i).val) + (∑ i, (y i).val)) % 2
      = (∑ i, ((x i).val + (y i).val)) % 2 := by
    rw [Finset.sum_add_distrib]
  have h3 : (∑ i : Fin d, ((x i).val + (y i).val)) % 2
      = (∑ i : Fin d, if x i ≠ y i then 1 else 0) % 2 := by
    rw [Finset.sum_nat_mod, Finset.sum_nat_mod (f := fun i => if x i ≠ y i then 1 else 0)]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro i _
    by_cases h : x i = y i
    · rw [h]
      simp only [ne_eq, not_true_eq_false, if_false]
      rcases fin2_cases (y i) with hy | hy <;> rw [hy] <;> decide
    · simp only [h, ne_eq, not_false_eq_true, if_true]
      rcases fin2_cases (x i) with hx | hx <;> rcases fin2_cases (y i) with hy | hy <;>
        first
          | (exact absurd (hx.trans hy.symm) h)
          | (rw [hx, hy]; decide)
  have h4 : (∑ i : Fin d, if x i ≠ y i then 1 else 0)
      = (Finset.univ.filter fun i => x i ≠ y i).card := by
    rw [Finset.card_filter]
  rw [h1, h2, h3, h4]

lemma gkwSide_lt {d : ℕ} (v : GKWPoint 2 d) : gkwSide v < 2 :=
  Nat.mod_lt _ (by norm_num)

/-- Two points of different parity disagree in an odd number of coordinates. -/
lemma gkwDiff_odd {d : ℕ} {x y : GKWPoint 2 d} (h : gkwSide x ≠ gkwSide y) :
    (Finset.univ.filter fun i => x i ≠ y i).card % 2 = 1 := by
  rw [← gkwSide_add]
  have hx := gkwSide_lt x
  have hy := gkwSide_lt y
  omega

lemma gkwDiff_even {d : ℕ} {x y : GKWPoint 2 d} (h : gkwSide x = gkwSide y) :
    (Finset.univ.filter fun i => x i ≠ y i).card % 2 = 0 := by
  rw [← gkwSide_add, h]
  omega

/-- A point with exactly one differing coordinate is the flip at that coordinate. -/
lemma gkwFlip_of_diff_one {d : ℕ} {x y : GKWPoint 2 d} {i : Fin d}
    (h : (Finset.univ.filter fun j => x j ≠ y j) = {i}) : y = gkwFlip x i := by
  classical
  funext j
  by_cases hj : j = i
  · subst hj
    have hmem : j ∈ (Finset.univ.filter fun k => x k ≠ y k) := by
      rw [h]; exact Finset.mem_singleton_self j
    have hne : x j ≠ y j := (Finset.mem_filter.1 hmem).2
    rw [gkwFlip_same]
    rcases fin2_cases (x j) with hx | hx <;> rcases fin2_cases (y j) with hy | hy <;>
      first
        | (exact absurd (hx.trans hy.symm) hne)
        | (rw [hx, hy]; decide)
  · have : j ∉ (Finset.univ.filter fun k => x k ≠ y k) := by
      rw [h]; simpa using hj
    have : x j = y j := by
      by_contra hc
      exact this (Finset.mem_filter.2 ⟨Finset.mem_univ j, hc⟩)
    rw [gkwFlip_ne _ hj, this]

lemma gkwFlip_diff {d : ℕ} (v : GKWPoint 2 d) (i : Fin d) :
    (Finset.univ.filter fun j => v j ≠ gkwFlip v i j) = {i} := by
  classical
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro h
    by_contra hj
    exact h (by rw [gkwFlip_ne _ hj])
  · intro h
    subst h
    rw [gkwFlip_same]
    exact fun hc => fin2_add_one_ne (v j) hc.symm

lemma gkwSide_flip {d : ℕ} (v : GKWPoint 2 d) (i : Fin d) :
    gkwSide (gkwFlip v i) ≠ gkwSide v := by
  intro h
  have := gkwDiff_even (x := v) (y := gkwFlip v i) h.symm
  rw [gkwFlip_diff] at this
  simp at this

/-- Points of a subcube agree outside the free coordinates. -/
lemma cube_agree {q d : ℕ} {S : Finset (Fin d)} {a : GKWPoint q d}
    {x y : GKWPoint q d} (hx : x ∈ {z : GKWPoint q d | ∀ i, i ∉ S → z i = a i})
    (hy : y ∈ {z : GKWPoint q d | ∀ i, i ∉ S → z i = a i}) :
    ∀ i, i ∉ S → x i = y i := by
  intro i hi
  exact (hx i hi).trans (hy i hi).symm

/-- A subcube can be described from any of its points. -/
lemma cube_rebase {q d : ℕ} {S : Finset (Fin d)} {a u : GKWPoint q d}
    (hu : u ∈ {z : GKWPoint q d | ∀ i, i ∉ S → z i = a i}) :
    {z : GKWPoint q d | ∀ i, i ∉ S → z i = a i}
      = {z : GKWPoint q d | ∀ i, i ∉ S → z i = u i} := by
  ext y
  constructor
  · intro hy i hi
    exact (hy i hi).trans (hu i hi).symm
  · intro hy i hi
    exact (hy i hi).trans (hu i hi)

lemma cube_mem_of_agree {q d : ℕ} {S : Finset (Fin d)} {a u y : GKWPoint q d}
    (hu : u ∈ {z : GKWPoint q d | ∀ i, i ∉ S → z i = a i})
    (h : ∀ i, i ∉ S → y i = u i) :
    y ∈ {z : GKWPoint q d | ∀ i, i ∉ S → z i = a i} := by
  intro i hi
  exact (h i hi).trans (hu i hi)

lemma cube_diff_subset {q d : ℕ} {S : Finset (Fin d)} {a : GKWPoint q d}
    {x y : GKWPoint q d} (hx : x ∈ {z : GKWPoint q d | ∀ i, i ∉ S → z i = a i})
    (hy : y ∈ {z : GKWPoint q d | ∀ i, i ∉ S → z i = a i}) :
    (Finset.univ.filter fun i => x i ≠ y i) ⊆ S := by
  classical
  intro i hi
  by_contra hiS
  exact (Finset.mem_filter.1 hi).2 (cube_agree hx hy i hiS)

/-- A flip inside the free coordinates stays in the subcube. -/
lemma cube_flip_mem {d : ℕ} {S : Finset (Fin d)} {a u : GKWPoint 2 d} {i : Fin d}
    (hu : u ∈ {z : GKWPoint 2 d | ∀ j, j ∉ S → z j = a j}) (hi : i ∈ S) :
    gkwFlip u i ∈ {z : GKWPoint 2 d | ∀ j, j ∉ S → z j = a j} := by
  refine cube_mem_of_agree hu ?_
  intro j hj
  exact gkwFlip_ne u (fun hc => hj (hc ▸ hi))

/-- Inside a subcube whose free set has at most two coordinates, two points of
different parity differ in exactly one coordinate. -/
lemma cube_diff_one {d : ℕ} {S : Finset (Fin d)} {a : GKWPoint 2 d}
    (hS : S.card ≤ 2) {x y : GKWPoint 2 d}
    (hx : x ∈ {z : GKWPoint 2 d | ∀ i, i ∉ S → z i = a i})
    (hy : y ∈ {z : GKWPoint 2 d | ∀ i, i ∉ S → z i = a i})
    (h : gkwSide x ≠ gkwSide y) :
    ∃ i ∈ S, (Finset.univ.filter fun j => x j ≠ y j) = {i} := by
  classical
  have hsub := cube_diff_subset hx hy
  have hcard : (Finset.univ.filter fun j => x j ≠ y j).card ≤ 2 :=
    le_trans (Finset.card_le_card hsub) hS
  have hodd := gkwDiff_odd h
  have h1 : (Finset.univ.filter fun j => x j ≠ y j).card = 1 := by omega
  obtain ⟨i, hi⟩ := Finset.card_eq_one.1 h1
  exact ⟨i, hsub (by rw [hi]; exact Finset.mem_singleton_self i), hi⟩

/-- The part of a partition containing a given vertex. -/
noncomputable def gkwPart {d : ℕ} (P : Set (Set (GKWPoint 2 d))) (v : GKWPoint 2 d) :
    Set (GKWPoint 2 d) := Classical.epsilon (fun B => B ∈ P ∧ v ∈ B)

/-- A chosen vertex of odd parity in a part. -/
noncomputable def gkwOdd {d : ℕ} (B : Set (GKWPoint 2 d)) : GKWPoint 2 d :=
  Classical.epsilon (fun u => u ∈ B ∧ gkwSide u = 1)

/-- The coordinate in which an even vertex differs from the chosen odd vertex of
its part. -/
noncomputable def gkwDir {d : ℕ} [Nonempty (Fin d)] (P : Set (Set (GKWPoint 2 d)))
    (v : GKWPoint 2 d) : Fin d :=
  Classical.epsilon (fun i => gkwFlip v i = gkwOdd (gkwPart P v))

lemma gkwPart_unique {d : ℕ} {P : Set (Set (GKWPoint 2 d))} (hdisj : P.Pairwise Disjoint)
    {B B' : Set (GKWPoint 2 d)} (hB : B ∈ P) (hB' : B' ∈ P) {v : GKWPoint 2 d}
    (hv : v ∈ B) (hv' : v ∈ B') : B = B' := by
  by_contra h
  exact Set.disjoint_left.1 (hdisj hB hB' h) hv hv'

lemma gkwMem_union {q d : ℕ} {D : Set ℕ} {A : Set (GKWPoint q d)}
    {P : Set (Set (GKWPoint q d))} (hP : P ∈ gkwPartitions q d D A)
    {v : GKWPoint q d} (hv : v ∈ A) : ∃ B ∈ P, v ∈ B := by
  have h := hP.2.2
  rw [← h] at hv
  exact hv

lemma gkwPart_subset {q d : ℕ} {D : Set ℕ} {A : Set (GKWPoint q d)}
    {P : Set (Set (GKWPoint q d))} (hP : P ∈ gkwPartitions q d D A)
    {B : Set (GKWPoint q d)} (hB : B ∈ P) : B ⊆ A := by
  intro x hx
  rw [← hP.2.2]
  exact ⟨B, hB, hx⟩

lemma gkwPart_mem {d : ℕ} {D : Set ℕ} {A : Set (GKWPoint 2 d)}
    {P : Set (Set (GKWPoint 2 d))} (hP : P ∈ gkwPartitions 2 d D A)
    {v : GKWPoint 2 d} (hv : v ∈ A) : gkwPart P v ∈ P ∧ v ∈ gkwPart P v := by
  obtain ⟨B, hB, hvB⟩ := gkwMem_union hP hv
  exact Classical.epsilon_spec (p := fun B => B ∈ P ∧ v ∈ B) ⟨B, hB, hvB⟩

lemma gkwPart_eq {d : ℕ} {D : Set ℕ} {A : Set (GKWPoint 2 d)}
    {P : Set (Set (GKWPoint 2 d))} (hP : P ∈ gkwPartitions 2 d D A)
    {B : Set (GKWPoint 2 d)} (hB : B ∈ P) {v : GKWPoint 2 d} (hv : v ∈ B) :
    gkwPart P v = B := by
  have hvA : v ∈ A := gkwPart_subset hP hB hv
  obtain ⟨hmem, hvmem⟩ := gkwPart_mem hP hvA
  exact gkwPart_unique hP.2.1 hmem hB hvmem hv

lemma cube_mem_base {q d : ℕ} {S : Finset (Fin d)} {a : GKWPoint q d} :
    a ∈ {z : GKWPoint q d | ∀ i, i ∉ S → z i = a i} := fun _ _ => rfl

/-- A subcube of positive dimension contains a vertex of each parity. -/
lemma cube_has_side {d : ℕ} {B : Set (GKWPoint 2 d)} {r : ℕ} (hB : gkwCube B r)
    (hr : 1 ≤ r) (j : ℕ) (hj : j < 2) : ∃ u ∈ B, gkwSide u = j := by
  classical
  obtain ⟨S, a, hcard, rfl⟩ := hB
  have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨i, hi⟩ := hSne
  have ha : a ∈ {z : GKWPoint 2 d | ∀ k, k ∉ S → z k = a k} := cube_mem_base
  by_cases h : gkwSide a = j
  · exact ⟨a, ha, h⟩
  · refine ⟨gkwFlip a i, cube_flip_mem ha hi, ?_⟩
    have h1 : gkwSide (gkwFlip a i) ≠ gkwSide a := gkwSide_flip a i
    have h2 := gkwSide_lt a
    have h3 := gkwSide_lt (gkwFlip a i)
    omega

lemma gkwOdd_spec {d : ℕ} {B : Set (GKWPoint 2 d)} (h : ∃ u ∈ B, gkwSide u = 1) :
    gkwOdd B ∈ B ∧ gkwSide (gkwOdd B) = 1 := by
  obtain ⟨u, hu, hs⟩ := h
  exact Classical.epsilon_spec (p := fun u => u ∈ B ∧ gkwSide u = 1) ⟨u, hu, hs⟩

/-- The defining property of the recorded coordinate. -/
lemma gkwDir_spec {d : ℕ} [Nonempty (Fin d)] {D : Set ℕ} (hD : D ⊆ ({1, 2} : Set ℕ))
    {A : Set (GKWPoint 2 d)} {P : Set (Set (GKWPoint 2 d))}
    (hP : P ∈ gkwPartitions 2 d D A) {v : GKWPoint 2 d} (hv : v ∈ A)
    (hs : gkwSide v = 0) :
    gkwFlip v (gkwDir P v) = gkwOdd (gkwPart P v) := by
  classical
  obtain ⟨hmem, hvmem⟩ := gkwPart_mem hP hv
  obtain ⟨r, hrD, hcube⟩ := hP.1 _ hmem
  have hr : r = 1 ∨ r = 2 := by
    have := hD hrD
    simpa using this
  obtain ⟨S, a, hcard, hBeq⟩ := hcube
  have hr1 : 1 ≤ r := by omega
  have hodd : ∃ u ∈ gkwPart P v, gkwSide u = 1 :=
    cube_has_side ⟨S, a, hcard, hBeq⟩ hr1 1 (by norm_num)
  obtain ⟨hu, hus⟩ := gkwOdd_spec hodd
  have hu' : gkwOdd (gkwPart P v) ∈ {x : GKWPoint 2 d | ∀ i, i ∉ S → x i = a i} :=
    hBeq ▸ hu
  have hv' : v ∈ {x : GKWPoint 2 d | ∀ i, i ∉ S → x i = a i} := hBeq ▸ hvmem
  have hSle : S.card ≤ 2 := by omega
  obtain ⟨i, _, hfilter⟩ := cube_diff_one hSle hv' hu' (by rw [hs, hus]; omega)
  have hflip : gkwOdd (gkwPart P v) = gkwFlip v i := gkwFlip_of_diff_one hfilter
  exact Classical.epsilon_spec (p := fun i => gkwFlip v i = gkwOdd (gkwPart P v))
    ⟨i, hflip.symm⟩

lemma gkwFlip_involutive {d : ℕ} (v : GKWPoint 2 d) (i : Fin d) :
    gkwFlip (gkwFlip v i) i = v := by
  funext j
  by_cases hj : j = i
  · subst hj
    rw [gkwFlip_same, gkwFlip_same]
    rcases fin2_cases (v j) with h | h <;> rw [h] <;> decide
  · rw [gkwFlip_ne _ hj, gkwFlip_ne _ hj]

lemma gkwFlip_ne_flip {d : ℕ} (u : GKWPoint 2 d) {i j : Fin d} (h : i ≠ j) :
    gkwFlip u i ≠ gkwFlip u j := by
  intro hc
  have := congrFun hc i
  rw [gkwFlip_same, gkwFlip_ne _ h] at this
  exact fin2_add_one_ne (u i) this

/-- In a one-dimensional subcube based at a point, every point is that point or
its flip. -/
lemma cube_one_eq {d : ℕ} {j : Fin d} {u x : GKWPoint 2 d}
    (hx : ∀ i, i ∉ ({j} : Finset (Fin d)) → x i = u i) : x = u ∨ x = gkwFlip u j := by
  classical
  by_cases h : x j = u j
  · left
    funext i
    by_cases hi : i = j
    · subst hi; exact h
    · exact hx i (by simpa using hi)
  · right
    funext i
    by_cases hi : i = j
    · subst hi
      rw [gkwFlip_same]
      rcases fin2_cases (x i) with hxv | hxv <;> rcases fin2_cases (u i) with huv | huv <;>
        first
          | (exact absurd (hxv.trans huv.symm) h)
          | (rw [hxv, huv]; decide)
    · rw [gkwFlip_ne _ hi]
      exact hx i (by simpa using hi)

/-- In a two-dimensional subcube based at an odd point, the points of even parity
are the two single flips. -/
lemma cube_two_even {d : ℕ} {j k : Fin d} (hjk : j ≠ k) {u x : GKWPoint 2 d}
    (hu : gkwSide u = 1) (hx : ∀ i, i ∉ ({j, k} : Finset (Fin d)) → x i = u i)
    (hxs : gkwSide x = 0) : x = gkwFlip u j ∨ x = gkwFlip u k := by
  classical
  have hsub : (Finset.univ.filter fun i => u i ≠ x i) ⊆ ({j, k} : Finset (Fin d)) := by
    intro i hi
    by_contra hic
    exact (Finset.mem_filter.1 hi).2 (hx i hic).symm
  have hcard : (Finset.univ.filter fun i => u i ≠ x i).card ≤ 2 :=
    le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _ |>.trans (by simp))
  have hodd : (Finset.univ.filter fun i => u i ≠ x i).card % 2 = 1 :=
    gkwDiff_odd (by rw [hu, hxs]; omega)
  have h1 : (Finset.univ.filter fun i => u i ≠ x i).card = 1 := by omega
  obtain ⟨i, hi⟩ := Finset.card_eq_one.1 h1
  have himem : i ∈ ({j, k} : Finset (Fin d)) :=
    hsub (by rw [hi]; exact Finset.mem_singleton_self i)
  have hxi : x = gkwFlip u i := gkwFlip_of_diff_one hi
  rcases Finset.mem_insert.1 himem with h | h
  · exact Or.inl (by rw [hxi, h])
  · exact Or.inr (by rw [hxi, Finset.mem_singleton.1 h])

/-- The free coordinates recorded by the encoding at an even vertex. -/
noncomputable def gkwDirs {d : ℕ} (A : Set (GKWPoint 2 d)) (s : GKWPoint 2 d → Fin d)
    (v : GKWPoint 2 d) : Finset (Fin d) :=
  insert (s v) (Finset.univ.filter fun i => ∃ w, w ∈ A ∧ gkwSide w = 0 ∧ w ≠ v ∧
      gkwFlip w (s w) = gkwFlip v (s v) ∧ s w = i)

/-- The part reconstructed from the encoding at an even vertex. -/
noncomputable def gkwRecon {d : ℕ} (A : Set (GKWPoint 2 d)) (s : GKWPoint 2 d → Fin d)
    (v : GKWPoint 2 d) : Set (GKWPoint 2 d) :=
  {x | ∀ i, i ∉ gkwDirs A s v → x i = gkwFlip v (s v) i}

/-- An even vertex naming the same odd vertex lies in the same part. -/
lemma gkwSame_part {d : ℕ} [Nonempty (Fin d)] {D : Set ℕ} (hD : D ⊆ ({1, 2} : Set ℕ))
    {A : Set (GKWPoint 2 d)} {P : Set (Set (GKWPoint 2 d))}
    (hP : P ∈ gkwPartitions 2 d D A) {v w : GKWPoint 2 d} (hv : v ∈ A) (hvs : gkwSide v = 0)
    (hw : w ∈ A) (hws : gkwSide w = 0)
    (hname : gkwFlip w (gkwDir P w) = gkwFlip v (gkwDir P v)) :
    gkwPart P w = gkwPart P v ∧ w ∈ gkwPart P v := by
  have hv' := gkwDir_spec hD hP hv hvs
  have hw' := gkwDir_spec hD hP hw hws
  obtain ⟨hvmem, hvin⟩ := gkwPart_mem hP hv
  obtain ⟨hwmem, hwin⟩ := gkwPart_mem hP hw
  have hoddv : gkwOdd (gkwPart P v) ∈ gkwPart P v := by
    obtain ⟨r, hrD, hcube⟩ := hP.1 _ hvmem
    have hr : r = 1 ∨ r = 2 := by have := hD hrD; simpa using this
    exact (gkwOdd_spec (cube_has_side hcube (by omega) 1 (by norm_num))).1
  have hoddw : gkwOdd (gkwPart P w) ∈ gkwPart P w := by
    obtain ⟨r, hrD, hcube⟩ := hP.1 _ hwmem
    have hr : r = 1 ∨ r = 2 := by have := hD hrD; simpa using this
    exact (gkwOdd_spec (cube_has_side hcube (by omega) 1 (by norm_num))).1
  have hsame : gkwOdd (gkwPart P w) = gkwOdd (gkwPart P v) := by
    rw [← hv', ← hw', hname]
  have heq : gkwPart P w = gkwPart P v :=
    gkwPart_unique hP.2.1 hwmem hvmem hoddw (by rw [hsame]; exact hoddv)
  exact ⟨heq, heq ▸ hwin⟩

lemma gkwDir_eq_of_flip {d : ℕ} {w u : GKWPoint 2 d} {k m : Fin d}
    (hwu : w = gkwFlip u k) (hname : gkwFlip w m = u) : m = k := by
  by_contra hmk
  have h1 := congrFun hname k
  rw [gkwFlip_ne _ (Ne.symm hmk)] at h1
  rw [hwu, gkwFlip_same] at h1
  exact fin2_add_one_ne (u k) h1

/-- The part of an even vertex is the one reconstructed from the encoding. -/
lemma gkwPart_eq_recon {d : ℕ} [Nonempty (Fin d)] {D : Set ℕ} (hD : D ⊆ ({1, 2} : Set ℕ))
    {A : Set (GKWPoint 2 d)} {P : Set (Set (GKWPoint 2 d))}
    (hP : P ∈ gkwPartitions 2 d D A) {v : GKWPoint 2 d} (hv : v ∈ A)
    (hvs : gkwSide v = 0) :
    gkwPart P v = gkwRecon A (gkwDir P) v := by
  classical
  obtain ⟨hvmem, hvin⟩ := gkwPart_mem hP hv
  obtain ⟨r, hrD, S, a, hcard, hBeq⟩ := hP.1 _ hvmem
  have hr : r = 1 ∨ r = 2 := by have := hD hrD; simpa using this
  have hu : gkwFlip v (gkwDir P v) = gkwOdd (gkwPart P v) := gkwDir_spec hD hP hv hvs
  have hoddspec := gkwOdd_spec (B := gkwPart P v)
    (cube_has_side ⟨S, a, hcard, hBeq⟩ (by omega) 1 (by norm_num))
  have huin : gkwFlip v (gkwDir P v) ∈ gkwPart P v := by rw [hu]; exact hoddspec.1
  have huodd : gkwSide (gkwFlip v (gkwDir P v)) = 1 := by rw [hu]; exact hoddspec.2
  have hBu : gkwPart P v = {x : GKWPoint 2 d | ∀ i, i ∉ S → x i = gkwFlip v (gkwDir P v) i} := by
    rw [hBeq]
    exact cube_rebase (hBeq ▸ huin)
  have hjS : gkwDir P v ∈ S := by
    by_contra hc
    have h1 : v (gkwDir P v) = gkwFlip v (gkwDir P v) (gkwDir P v) := by
      rw [hBu] at hvin
      exact hvin _ hc
    rw [gkwFlip_same] at h1
    exact fin2_add_one_ne (v (gkwDir P v)) h1.symm
  have hvflip : v = gkwFlip (gkwFlip v (gkwDir P v)) (gkwDir P v) :=
    (gkwFlip_involutive v (gkwDir P v)).symm
  -- every even vertex naming the same odd vertex lies in the part
  have hin : ∀ w : GKWPoint 2 d, w ∈ A → gkwSide w = 0 →
      gkwFlip w (gkwDir P w) = gkwFlip v (gkwDir P v) → w ∈ gkwPart P v := by
    intro w hw hws hname
    exact (gkwSame_part hD hP hv hvs hw hws hname).2
  rcases hr with hr | hr
  · -- one-dimensional part
    subst hr
    obtain ⟨i₀, hS⟩ := Finset.card_eq_one.1 hcard
    have hSj : S = {gkwDir P v} := by
      rw [hS] at hjS ⊢
      rw [Finset.mem_singleton.1 hjS]
    have hfilter : (Finset.univ.filter fun i => ∃ w, w ∈ A ∧ gkwSide w = 0 ∧ w ≠ v ∧
        gkwFlip w (gkwDir P w) = gkwFlip v (gkwDir P v) ∧ gkwDir P w = i) = ∅ := by
      refine Finset.eq_empty_of_forall_notMem ?_
      intro i hi
      obtain ⟨w, hw, hws, hwv, hname, _⟩ := (Finset.mem_filter.1 hi).2
      have hwin : w ∈ gkwPart P v := hin w hw hws hname
      rw [hBu, hSj] at hwin
      rcases cube_one_eq hwin with h | h
      · rw [h] at hws; omega
      · exact hwv (by rw [h, ← hvflip])
    have hdirs : gkwDirs A (gkwDir P) v = {gkwDir P v} := by
      unfold gkwDirs
      rw [hfilter]
      simp
    rw [hBu, hSj]
    unfold gkwRecon
    rw [hdirs]
  · -- two-dimensional part
    subst hr
    obtain ⟨k, hk, hSjk⟩ : ∃ k, k ≠ gkwDir P v ∧ S = {gkwDir P v, k} := by
      have h1 : ({gkwDir P v} : Finset (Fin d)) ⊆ S := by
        simpa using hjS
      have h2 : (S \ {gkwDir P v}).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.2 h1, hcard]
        simp
      obtain ⟨k, hk⟩ := Finset.card_eq_one.1 h2
      have hkS : k ∈ S := (Finset.mem_sdiff.1 (by rw [hk]; exact Finset.mem_singleton_self k)).1
      have hkne : k ≠ gkwDir P v := by
        have := (Finset.mem_sdiff.1 (by rw [hk]; exact Finset.mem_singleton_self k)).2
        simpa using this
      refine ⟨k, hkne, Finset.eq_of_subset_of_card_le ?_ ?_⟩
      · intro x hx
        by_cases hxj : x = gkwDir P v
        · exact Finset.mem_insert.2 (Or.inl hxj)
        · have hxs : x ∈ S \ {gkwDir P v} :=
            Finset.mem_sdiff.2 ⟨hx, by simpa using hxj⟩
          rw [hk] at hxs
          exact Finset.mem_insert.2 (Or.inr (by simpa using hxs))
      · rw [hcard]
        exact le_trans (Finset.card_insert_le _ _) (by simp)
    -- the second even vertex of the part
    set u := gkwFlip v (gkwDir P v) with hudef
    set w₀ := gkwFlip u k with hw₀def
    have hw₀in : w₀ ∈ gkwPart P v := by
      rw [hBu]
      refine cube_flip_mem (a := u) ?_ (by rw [hSjk]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self k))
      intro i _
      rfl
    have hw₀A : w₀ ∈ A := gkwPart_subset hP hvmem hw₀in
    have hw₀s : gkwSide w₀ = 0 := by
      have h1 : gkwSide w₀ ≠ gkwSide u := gkwSide_flip u k
      have h2 := gkwSide_lt w₀
      omega
    have hw₀v : w₀ ≠ v := by
      rw [hvflip]
      exact gkwFlip_ne_flip u hk
    have hw₀name : gkwFlip w₀ (gkwDir P w₀) = u := by
      have h1 : gkwPart P w₀ = gkwPart P v := gkwPart_eq hP hvmem hw₀in
      have h2 := gkwDir_spec hD hP hw₀A hw₀s
      rw [h1, ← hu] at h2
      exact h2
    have hw₀dir : gkwDir P w₀ = k := gkwDir_eq_of_flip hw₀def hw₀name
    have hfilter : (Finset.univ.filter fun i => ∃ w, w ∈ A ∧ gkwSide w = 0 ∧ w ≠ v ∧
        gkwFlip w (gkwDir P w) = u ∧ gkwDir P w = i) = {k} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨w, hw, hws, hwv, hname, hdir⟩
        have hwin : w ∈ gkwPart P v := hin w hw hws hname
        rw [hBu, hSjk] at hwin
        rcases cube_two_even (u := u) (Ne.symm hk) huodd hwin hws with h | h
        · exact absurd (by rw [h, ← hvflip]) hwv
        · rw [← hdir, h, hw₀dir]
      · intro hi
        exact ⟨w₀, hw₀A, hw₀s, hw₀v, hw₀name, by rw [hw₀dir, hi]⟩
    have hdirs : gkwDirs A (gkwDir P) v = S := by
      unfold gkwDirs
      rw [← hudef, hfilter, hSjk]
    rw [hBu]
    unfold gkwRecon
    rw [hdirs, ← hudef]

/-- The reconstruction depends on the ambient set only through its even vertices
and on the encoding only through its values there. -/
lemma gkwRecon_congr {d : ℕ} {A A' : Set (GKWPoint 2 d)} {s t : GKWPoint 2 d → Fin d}
    (hAA : ∀ w, gkwSide w = 0 → (w ∈ A ↔ w ∈ A'))
    (h : ∀ w, w ∈ A → gkwSide w = 0 → s w = t w) {v : GKWPoint 2 d} (hv : v ∈ A)
    (hvs : gkwSide v = 0) : gkwRecon A s v = gkwRecon A' t v := by
  classical
  have hsv : s v = t v := h v hv hvs
  have hdirs : gkwDirs A s v = gkwDirs A' t v := by
    unfold gkwDirs
    rw [hsv]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨w, hw, hws, hwv, hname, hdir⟩
      refine ⟨w, (hAA w hws).1 hw, hws, hwv, ?_, ?_⟩
      · rw [← h w hw hws]; exact hname
      · rw [← h w hw hws]; exact hdir
    · rintro ⟨w, hw, hws, hwv, hname, hdir⟩
      have hwA : w ∈ A := (hAA w hws).2 hw
      refine ⟨w, hwA, hws, hwv, ?_, ?_⟩
      · rw [h w hwA hws]; exact hname
      · rw [h w hwA hws]; exact hdir
  unfold gkwRecon
  rw [hdirs, hsv]

/-- A partition is the family of parts reconstructed at its even vertices. -/
lemma gkwParts_eq {d : ℕ} [Nonempty (Fin d)] {D : Set ℕ} (hD : D ⊆ ({1, 2} : Set ℕ))
    {A : Set (GKWPoint 2 d)} {P : Set (Set (GKWPoint 2 d))}
    (hP : P ∈ gkwPartitions 2 d D A) :
    P = {B | ∃ v, v ∈ A ∧ gkwSide v = 0 ∧ B = gkwRecon A (gkwDir P) v} := by
  ext B
  constructor
  · intro hB
    obtain ⟨r, hrD, hcube⟩ := hP.1 _ hB
    have hr : r = 1 ∨ r = 2 := by have := hD hrD; simpa using this
    obtain ⟨v, hvB, hvs⟩ := cube_has_side hcube (by omega) 0 (by norm_num)
    have hvA : v ∈ A := gkwPart_subset hP hB hvB
    refine ⟨v, hvA, hvs, ?_⟩
    rw [← gkwPart_eq_recon hD hP hvA hvs, gkwPart_eq hP hB hvB]
  · rintro ⟨v, hvA, hvs, rfl⟩
    rw [← gkwPart_eq_recon hD hP hvA hvs]
    exact (gkwPart_mem hP hvA).1

/-- The encoding determines the partition, even across ambient sets with the same
even vertices. -/
lemma gkwDir_determines {d : ℕ} [Nonempty (Fin d)] {D : Set ℕ} (hD : D ⊆ ({1, 2} : Set ℕ))
    {A A' : Set (GKWPoint 2 d)} {P Q : Set (Set (GKWPoint 2 d))}
    (hP : P ∈ gkwPartitions 2 d D A) (hQ : Q ∈ gkwPartitions 2 d D A')
    (hAA : ∀ w, gkwSide w = 0 → (w ∈ A ↔ w ∈ A'))
    (h : ∀ v, v ∈ A → gkwSide v = 0 → gkwDir P v = gkwDir Q v) : P = Q := by
  rw [gkwParts_eq hD hP, gkwParts_eq hD hQ]
  ext B
  constructor
  · rintro ⟨v, hvA, hvs, rfl⟩
    exact ⟨v, (hAA v hvs).1 hvA, hvs, gkwRecon_congr hAA h hvA hvs⟩
  · rintro ⟨v, hvA, hvs, rfl⟩
    have hvA' : v ∈ A := (hAA v hvs).2 hvA
    exact ⟨v, hvA', hvs, (gkwRecon_congr hAA h hvA' hvs).symm⟩

/-- First bound: a balanced set has at most `d ^ b` partitions into edges and
squares. -/
theorem gkwBound_one {d : ℕ} (hd : 1 ≤ d) (A : Set (GKWPoint 2 d)) (b : ℕ)
    (hA : gkwBalanced A b) : (gkwPartitions 2 d {1, 2} A).ncard ≤ d ^ b := by
  classical
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hD : ({1, 2} : Set ℕ) ⊆ ({1, 2} : Set ℕ) := le_refl _
  have hinj : Set.InjOn
      (fun P => fun v : {v : GKWPoint 2 d // v ∈ A ∧ gkwSide v = 0} => gkwDir P v.1)
      (gkwPartitions 2 d {1, 2} A) := by
    intro P hP Q hQ hPQ
    refine gkwDir_determines hD hP hQ (fun w _ => Iff.rfl) ?_
    intro v hv hvs
    exact congrFun hPQ ⟨v, hv, hvs⟩
  have hcard := Set.ncard_le_ncard_of_injOn
    (f := fun P => fun v : {v : GKWPoint 2 d // v ∈ A ∧ gkwSide v = 0} => gkwDir P v.1)
    (t := (Set.univ : Set ({v : GKWPoint 2 d // v ∈ A ∧ gkwSide v = 0} → Fin d)))
    (fun a _ => Set.mem_univ _) hinj (Set.toFinite _)
  rw [Set.ncard_univ, Nat.card_fun] at hcard
  have h1 : Nat.card (Fin d) = d := by simp
  have h2 : Nat.card {v : GKWPoint 2 d // v ∈ A ∧ gkwSide v = 0} = b := hA 0 (by norm_num)
  rw [h1, h2] at hcard
  exact hcard

lemma gkwSide_eq_one {d : ℕ} {v : GKWPoint 2 d} (h : gkwSide v ≠ 0) : gkwSide v = 1 := by
  have := gkwSide_lt v
  omega

/-- Each parity class of the cube has half of its vertices. -/
lemma gkwEven_card {d : ℕ} (hd : 1 ≤ d) :
    Fintype.card {v : GKWPoint 2 d // gkwSide v = 0} = 2 ^ (d - 1) := by
  classical
  have htot : Fintype.card (GKWPoint 2 d) = 2 ^ d := by
    simp [GKWPoint]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (GKWPoint 2 d))) (p := fun v => gkwSide v = 0)
  have hneg : (Finset.univ.filter fun v : GKWPoint 2 d => ¬ gkwSide v = 0)
      = (Finset.univ.filter fun v : GKWPoint 2 d => gkwSide v = 1) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have := gkwSide_lt v
    omega
  have hbij : (Finset.univ.filter fun v : GKWPoint 2 d => gkwSide v = 0).card
      = (Finset.univ.filter fun v : GKWPoint 2 d => gkwSide v = 1).card := by
    refine Finset.card_nbij' (fun v => gkwFlip v ⟨0, hd⟩) (fun v => gkwFlip v ⟨0, hd⟩)
      ?_ ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      have h1 : gkwSide (gkwFlip v ⟨0, hd⟩) ≠ gkwSide v := gkwSide_flip v _
      have h2 := gkwSide_lt (gkwFlip v ⟨0, hd⟩)
      omega
    · intro v hv
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      have h1 : gkwSide (gkwFlip v ⟨0, hd⟩) ≠ gkwSide v := gkwSide_flip v _
      have h2 := gkwSide_lt (gkwFlip v ⟨0, hd⟩)
      omega
    · intro v _
      exact gkwFlip_involutive v _
    · intro v _
      exact gkwFlip_involutive v _
  rw [Fintype.card_subtype]
  have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by
    have : d - 1 + 1 = d := by omega
    calc 2 ^ d = 2 ^ (d - 1 + 1) := by rw [this]
      _ = 2 * 2 ^ (d - 1) := by ring
  rw [hneg, ← hbij, Finset.card_univ, htot] at hsplit
  omega

/-- The parts of positive dimension of a partition. -/
def gkwNonSing {d : ℕ} (P : Set (Set (GKWPoint 2 d))) : Set (Set (GKWPoint 2 d)) :=
  {B | B ∈ P ∧ ∀ a : GKWPoint 2 d, B ≠ {a}}

lemma gkwCube_zero {d : ℕ} {B : Set (GKWPoint 2 d)} (hB : gkwCube B 0) :
    ∃ a, B = {a} := by
  obtain ⟨S, a, hcard, rfl⟩ := hB
  refine ⟨a, ?_⟩
  have hS : S = ∅ := Finset.card_eq_zero.1 hcard
  subst hS
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, Finset.notMem_empty, not_false_eq_true,
    forall_const]
  constructor
  · intro h; funext i; exact h i
  · intro h i; rw [h]

lemma gkwCube_pos {d : ℕ} {B : Set (GKWPoint 2 d)} {r : ℕ} (hB : gkwCube B r)
    (hr : 1 ≤ r) : ∀ a : GKWPoint 2 d, B ≠ {a} := by
  classical
  obtain ⟨S, c, hcard, rfl⟩ := hB
  intro a hBa
  have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨i, hi⟩ := hSne
  have hc : c ∈ {x : GKWPoint 2 d | ∀ j, j ∉ S → x j = c j} := cube_mem_base
  have hf : gkwFlip c i ∈ {x : GKWPoint 2 d | ∀ j, j ∉ S → x j = c j} :=
    cube_flip_mem hc hi
  rw [hBa] at hc hf
  rw [Set.mem_singleton_iff] at hc hf
  exact gkwFlip_ne' c i (by rw [hf, hc])

/-- The parts of positive dimension form a partition of their union. -/
lemma gkwNonSing_mem {d : ℕ} {A : Set (GKWPoint 2 d)} {P : Set (Set (GKWPoint 2 d))}
    (hP : P ∈ gkwPartitions 2 d {0, 1, 2} A) :
    gkwNonSing P ∈ gkwPartitions 2 d {1, 2} (⋃₀ gkwNonSing P) := by
  refine ⟨?_, ?_, rfl⟩
  · intro B hB
    obtain ⟨r, hrD, hcube⟩ := hP.1 _ hB.1
    have hr : r = 0 ∨ r = 1 ∨ r = 2 := by simpa using hrD
    rcases hr with hr | hr | hr
    · subst hr
      obtain ⟨a, ha⟩ := gkwCube_zero hcube
      exact absurd ha (hB.2 a)
    · exact ⟨1, by norm_num, hr ▸ hcube⟩
    · exact ⟨2, by norm_num, hr ▸ hcube⟩
  · intro B hB B' hB' hne
    exact hP.2.1 hB.1 hB'.1 hne

/-- A vertex is covered by a part of positive dimension exactly when it is not a
singleton part. -/
lemma gkwNonSing_cover {d : ℕ} {P : Set (Set (GKWPoint 2 d))}
    (hP : P ∈ gkwPartitions 2 d {0, 1, 2} Set.univ) (v : GKWPoint 2 d) :
    v ∈ ⋃₀ gkwNonSing P ↔ {v} ∉ P := by
  constructor
  · rintro ⟨B, hB, hvB⟩ hsing
    have : B = {v} := gkwPart_unique hP.2.1 hB.1 hsing hvB rfl
    exact hB.2 v this
  · intro hsing
    obtain ⟨B, hB, hvB⟩ := gkwMem_union hP (Set.mem_univ v)
    refine ⟨B, ⟨hB, ?_⟩, hvB⟩
    intro a ha
    apply hsing
    have : a = v := by rw [ha] at hvB; exact (Set.mem_singleton_iff.1 hvB).symm
    rw [← this, ← ha]
    exact hB

/-- A partition into singletons, edges and squares is determined by its parts of
positive dimension. -/
lemma gkwNonSing_determines {d : ℕ} {P Q : Set (Set (GKWPoint 2 d))}
    (hP : P ∈ gkwPartitions 2 d {0, 1, 2} Set.univ)
    (hQ : Q ∈ gkwPartitions 2 d {0, 1, 2} Set.univ)
    (h : gkwNonSing P = gkwNonSing Q) : P = Q := by
  have key : ∀ (R : Set (Set (GKWPoint 2 d))), R ∈ gkwPartitions 2 d {0, 1, 2} Set.univ →
      R = gkwNonSing R ∪ {B | ∃ v, B = {v} ∧ v ∉ ⋃₀ gkwNonSing R} := by
    intro R hR
    ext B
    constructor
    · intro hB
      by_cases hsing : ∀ a : GKWPoint 2 d, B ≠ {a}
      · exact Or.inl ⟨hB, hsing⟩
      · push_neg at hsing
        obtain ⟨a, ha⟩ := hsing
        refine Or.inr ⟨a, ha, ?_⟩
        rw [gkwNonSing_cover hR a]
        rw [ha] at hB
        exact fun hc => hc hB
    · rintro (hB | ⟨v, rfl, hv⟩)
      · exact hB.1
      · rw [gkwNonSing_cover hR v] at hv
        exact not_not.1 hv
  rw [key P hP, key Q hQ, h]

/-- The even singleton vertices of a partition, as a finite set of even vertices. -/
noncomputable def gkwSingles {d : ℕ} (P : Set (Set (GKWPoint 2 d))) :
    Finset {v : GKWPoint 2 d // gkwSide v = 0} :=
  Finset.univ.filter fun v => {v.1} ∈ P

lemma gkwSingles_card {d : ℕ} {P : Set (Set (GKWPoint 2 d))} {t : ℕ}
    (h : gkwBalanced {v : GKWPoint 2 d | {v} ∈ P} t) : (gkwSingles P).card = t := by
  classical
  have hb := h 0 (by norm_num)
  rw [← hb, Set.ncard_eq_toFinset_card']
  refine Finset.card_bij (fun (v : {v : GKWPoint 2 d // gkwSide v = 0}) _ => v.1) ?_ ?_ ?_
  · intro v hv
    rw [Set.mem_toFinset]
    exact ⟨(Finset.mem_filter.1 hv).2, v.2⟩
  · intro v _ w _ hvw
    exact Subtype.ext hvw
  · intro x hx
    rw [Set.mem_toFinset] at hx
    exact ⟨⟨x, hx.2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx.1⟩, rfl⟩

lemma gkwSingles_mem {d : ℕ} {P : Set (Set (GKWPoint 2 d))} {w : GKWPoint 2 d}
    (hw : gkwSide w = 0) : (⟨w, hw⟩ : {v : GKWPoint 2 d // gkwSide v = 0}) ∈ gkwSingles P
      ↔ {w} ∈ P := by
  classical
  simp [gkwSingles]

/-- Second bound: partitions into singletons, edges and squares with a prescribed
number of singletons of each parity. -/
theorem gkwBound_two {d : ℕ} (hd : 1 ≤ d) (t : ℕ) (ht : t ≤ 2 ^ (d - 1)) :
    {P ∈ gkwPartitions 2 d {0, 1, 2} Set.univ |
        gkwBalanced {v : GKWPoint 2 d | {v} ∈ P} t}.ncard
      ≤ Nat.choose (2 ^ (d - 1)) t * d ^ (2 ^ (d - 1) - t) := by
  classical
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hEcard : Fintype.card {v : GKWPoint 2 d // gkwSide v = 0} = 2 ^ (d - 1) :=
    gkwEven_card hd
  have hD : ({1, 2} : Set ℕ) ⊆ ({1, 2} : Set ℕ) := le_refl _
  set S := {P ∈ gkwPartitions 2 d {0, 1, 2} Set.univ |
    gkwBalanced {v : GKWPoint 2 d | {v} ∈ P} t} with hS
  set Ts : Finset (Finset {v : GKWPoint 2 d // gkwSide v = 0}) :=
    Finset.univ.filter fun T => T.card = t with hTs
  have hmaps : ∀ P ∈ S.toFinset, gkwSingles P ∈ Ts := by
    intro P hP
    rw [Set.mem_toFinset, hS] at hP
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, gkwSingles_card hP.2⟩
  have hfib : ∀ T ∈ Ts, (S.toFinset.filter fun P => gkwSingles P = T).card
      ≤ d ^ (2 ^ (d - 1) - t) := by
    intro T hT
    have hTcard : T.card = t := (Finset.mem_filter.1 hT).2
    have huniv : (Finset.univ : Finset (↥(Tᶜ) → Fin d)).card = d ^ (2 ^ (d - 1) - t) := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Finset.card_compl, hEcard,
        hTcard, Fintype.card_fin]
    rw [← huniv]
    refine Finset.card_le_card_of_injOn
      (fun P => fun v : ↥(Tᶜ) => gkwDir (gkwNonSing P) v.1.1)
      (fun P _ => Finset.mem_univ _) ?_
    intro P hP Q hQ hPQ
    rw [Finset.mem_coe, Finset.mem_filter, Set.mem_toFinset, hS] at hP hQ
    obtain ⟨⟨hPpart, hPbal⟩, hPT⟩ := hP
    obtain ⟨⟨hQpart, hQbal⟩, hQT⟩ := hQ
    have hsing : ∀ w : GKWPoint 2 d, gkwSide w = 0 → ({w} ∈ P ↔ {w} ∈ Q) := by
      intro w hw
      rw [← gkwSingles_mem (P := P) hw, ← gkwSingles_mem (P := Q) hw, hPT, hQT]
    refine gkwNonSing_determines hPpart hQpart ?_
    refine gkwDir_determines hD (gkwNonSing_mem hPpart) (gkwNonSing_mem hQpart) ?_ ?_
    · intro w hw
      rw [gkwNonSing_cover hPpart w, gkwNonSing_cover hQpart w, hsing w hw]
    · intro v hv hvs
      have hvP : {v} ∉ P := (gkwNonSing_cover hPpart v).1 hv
      have hmem : (⟨v, hvs⟩ : {v : GKWPoint 2 d // gkwSide v = 0}) ∈ Tᶜ := by
        rw [Finset.mem_compl, ← hPT]
        rw [gkwSingles_mem hvs]
        exact hvP
      exact congrFun hPQ ⟨⟨v, hvs⟩, hmem⟩
  have hcard : Ts.card = Nat.choose (2 ^ (d - 1)) t := by
    have h1 : Fintype.card {T : Finset {v : GKWPoint 2 d // gkwSide v = 0} // T.card = t}
        = Nat.choose (Fintype.card {v : GKWPoint 2 d // gkwSide v = 0}) t :=
      Fintype.card_finset_len t
    rw [hEcard] at h1
    rw [hTs, ← h1, Fintype.card_subtype]
  rw [Set.ncard_eq_toFinset_card' S, Finset.card_eq_sum_card_fiberwise hmaps]
  calc ∑ T ∈ Ts, (S.toFinset.filter fun P => gkwSingles P = T).card
      ≤ ∑ _T ∈ Ts, d ^ (2 ^ (d - 1) - t) := Finset.sum_le_sum hfib
    _ = Ts.card * d ^ (2 ^ (d - 1) - t) := by rw [Finset.sum_const, smul_eq_mul]
    _ = Nat.choose (2 ^ (d - 1)) t * d ^ (2 ^ (d - 1) - t) := by rw [hcard]

theorem wishpool_solution : wishpool_target_prop :=
  fun d hd => ⟨fun A b hA => gkwBound_one hd A b hA, fun t ht => gkwBound_two hd t ht⟩

