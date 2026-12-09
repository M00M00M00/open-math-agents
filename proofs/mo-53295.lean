import OMAStatements.S_mo_53295
import Mathlib

namespace LabA
open OMA.S_mo_53295

theorem faceAdj_symm {s : ℕ} {a b : Cell s} (h : FaceAdj a b) : FaceAdj b a := by
  unfold FaceAdj at h ⊢
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨h1.symm, h2.symm, h3.symm⟩
  · exact Or.inr (Or.inl ⟨h1.symm, h2.symm, h3.symm⟩)
  · exact Or.inr (Or.inr ⟨h1.symm, h2.symm, h3.symm⟩)

/-- Two cells are joined by a chain of face-adjacent cells of one colour. -/
def mono {s : ℕ} (col : Cell s → Bool) (a b : Cell s) : Prop :=
  Relation.ReflTransGen (fun x y => FaceAdj x y ∧ col x = col y) a b

theorem mono_symm {s : ℕ} (col : Cell s → Bool) {a b : Cell s} (h : mono col a b) :
    mono col b a := by
  unfold mono at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h2 ih => exact Relation.ReflTransGen.head ⟨faceAdj_symm h2.1, h2.2.symm⟩ ih

def pieceSetoid {s : ℕ} (col : Cell s → Bool) : Setoid (Cell s) where
  r := mono col
  iseqv := ⟨fun _ => Relation.ReflTransGen.refl, fun h => mono_symm col h,
    fun h1 h2 => Relation.ReflTransGen.trans h1 h2⟩

/-- Every colouring is an assembly: the pieces are the monochromatic face-components. -/
def asm {s : ℕ} (col : Cell s → Bool) : Assembly s where
  piece := pieceSetoid col
  color := col
  color_const := by
    intro a b h
    change mono col a b at h
    unfold mono at h
    induction h with
    | refl => rfl
    | tail _ h2 ih => exact ih.trans h2.2
  connected := by
    intro a b h
    change mono col a b at h
    unfold mono at h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ h2 ih =>
      exact Relation.ReflTransGen.tail ih ⟨h2.1, Relation.ReflTransGen.single h2⟩
  valid := by
    intro a b hab hn hc
    exact hn (Relation.ReflTransGen.single ⟨hab, hc⟩)

/-- The red cells: rods in the planes `x = 4g`, steps in `x = 4g+1`, columns in `x = 4g+2`. -/
def RedN (F : ℕ → ℕ → ℕ) (x y z : ℕ) : Prop :=
  (x % 4 = 0 ∧ z % 2 = 0 ∧ y ≤ 2 * F (x / 4) (z / 2)) ∨
  (x % 4 = 1 ∧ z % 2 = 0 ∧ y = 2 * F (x / 4) (z / 2)) ∨
  (x % 4 = 2 ∧ y % 2 = 0)

/-- The label of a cell: the index of the column its wire leads to. -/
def LabN (F : ℕ → ℕ → ℕ) (x y z : ℕ) : ℕ :=
  if x % 4 = 2 then y / 2 else F (x / 4) (z / 2)

theorem adjX (F : ℕ → ℕ → ℕ) (x y z : ℕ) (h1 : RedN F x y z) (h2 : RedN F (x + 1) y z) :
    LabN F x y z = LabN F (x + 1) y z := by
  unfold RedN at h1 h2
  unfold LabN
  have e : x % 4 ≠ 3 → (x + 1) / 4 = x / 4 := by omega
  rcases h1 with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2⟩ <;>
  rcases h2 with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2⟩ <;>
  first
  | omega
  | (rw [e (by omega)]; split_ifs <;> omega)

theorem adjY (F : ℕ → ℕ → ℕ) (x y z : ℕ) (h1 : RedN F x y z) (h2 : RedN F x (y + 1) z) :
    LabN F x y z = LabN F x (y + 1) z := by
  unfold RedN at h1 h2
  unfold LabN
  rcases h1 with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2⟩ <;>
  rcases h2 with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2⟩ <;>
  first
  | omega
  | (split_ifs <;> omega)

theorem adjZ (F : ℕ → ℕ → ℕ) (x y z : ℕ) (h1 : RedN F x y z) (h2 : RedN F x y (z + 1)) :
    LabN F x y z = LabN F x y (z + 1) := by
  unfold RedN at h1 h2
  unfold LabN
  rcases h1 with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2⟩ <;>
  rcases h2 with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2⟩ <;>
  first
  | omega
  | (split_ifs <;> omega)

/-- Face-adjacent red cells have the same label. -/
theorem lab_adj (F : ℕ → ℕ → ℕ) {s : ℕ} (a b : Cell s) (h : FaceAdj a b)
    (ha : RedN F a.1 a.2.1 a.2.2) (hb : RedN F b.1 b.2.1 b.2.2) :
    LabN F a.1 a.2.1 a.2.2 = LabN F b.1 b.2.1 b.2.2 := by
  obtain ⟨x, y, z⟩ := a
  obtain ⟨x', y', z'⟩ := b
  unfold FaceAdj at h
  dsimp only at h ha hb ⊢
  rcases h with ⟨h1 | h1, rfl, rfl⟩ | ⟨rfl, h1 | h1, rfl⟩ | ⟨rfl, rfl, h1 | h1⟩
  · rw [← h1] at hb ⊢
    exact adjX F _ _ _ ha hb
  · rw [← h1] at ha ⊢
    exact (adjX F _ _ _ hb ha).symm
  · rw [← h1] at hb ⊢
    exact adjY F _ _ _ ha hb
  · rw [← h1] at ha ⊢
    exact (adjY F _ _ _ hb ha).symm
  · rw [← h1] at hb ⊢
    exact adjZ F _ _ _ ha hb
  · rw [← h1] at ha ⊢
    exact (adjZ F _ _ _ hb ha).symm

/-- The colouring: red is `true`. -/
noncomputable def col {s : ℕ} (F : ℕ → ℕ → ℕ) (a : Cell s) : Bool :=
  @decide (RedN F a.1 a.2.1 a.2.2) (Classical.propDecidable _)

theorem col_iff {s : ℕ} (F : ℕ → ℕ → ℕ) (a : Cell s) :
    col F a = true ↔ RedN F a.1 a.2.1 a.2.2 := by
  unfold col
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

/-- Along a monochromatic chain starting at a red cell everything is red with one label. -/
theorem chain_lab {s : ℕ} (F : ℕ → ℕ → ℕ) {a b : Cell s} (h : mono (col F) a b)
    (ha : RedN F a.1 a.2.1 a.2.2) :
    RedN F b.1 b.2.1 b.2.2 ∧ LabN F a.1 a.2.1 a.2.2 = LabN F b.1 b.2.1 b.2.2 := by
  unfold mono at h
  induction h with
  | refl => exact ⟨ha, rfl⟩
  | tail _ h2 ih =>
    obtain ⟨hr, hl⟩ := ih
    have hc := (col_iff F _).1 (h2.2.symm.trans ((col_iff F _).2 hr))
    exact ⟨hc, hl.trans (lab_adj F _ _ h2.1 hr hc)⟩

theorem red_rod (F : ℕ → ℕ → ℕ) (g i y : ℕ) (h : y ≤ 2 * F g i) :
    RedN F (4 * g) y (2 * i) := by
  have e1 : 4 * g / 4 = g := by omega
  have e2 : 2 * i / 2 = i := by omega
  unfold RedN
  rw [e1, e2]
  exact Or.inl ⟨by omega, by omega, h⟩

theorem red_step (F : ℕ → ℕ → ℕ) (g i y : ℕ) (h : y = 2 * F g i) :
    RedN F (4 * g + 1) y (2 * i) := by
  have e1 : (4 * g + 1) / 4 = g := by omega
  have e2 : 2 * i / 2 = i := by omega
  unfold RedN
  rw [e1, e2]
  exact Or.inr (Or.inl ⟨by omega, by omega, h⟩)

theorem red_col (F : ℕ → ℕ → ℕ) (g t z : ℕ) : RedN F (4 * g + 2) (2 * t) z := by
  unfold RedN
  exact Or.inr (Or.inr ⟨by omega, by omega⟩)

theorem step_mono {s : ℕ} (F : ℕ → ℕ → ℕ) {a b : Cell s} (c : Cell s)
    (h : mono (col F) a b) (hab : FaceAdj b c)
    (hb : RedN F b.1 b.2.1 b.2.2) (hc : RedN F c.1 c.2.1 c.2.2) : mono (col F) a c :=
  Relation.ReflTransGen.tail h ⟨hab, ((col_iff F b).2 hb).trans ((col_iff F c).2 hc).symm⟩

theorem rod_path {s : ℕ} (F : ℕ → ℕ → ℕ) (g i : ℕ) (hx : 4 * g < s) (hz : 2 * i < s)
    (h0 : 0 < s) : ∀ (y : ℕ) (hy : y < s), y ≤ 2 * F g i →
      mono (col F) ((⟨4 * g, hx⟩, ⟨0, h0⟩, ⟨2 * i, hz⟩) : Cell s)
        (⟨4 * g, hx⟩, ⟨y, hy⟩, ⟨2 * i, hz⟩) := by
  intro y
  induction y with
  | zero =>
    intro hy _
    exact Relation.ReflTransGen.refl
  | succ y ih =>
    intro hy hle
    exact step_mono F _ (ih (by omega) (by omega)) (Or.inr (Or.inl ⟨rfl, Or.inl rfl, rfl⟩))
      (red_rod F g i y (by omega)) (red_rod F g i (y + 1) hle)

theorem col_path {s : ℕ} (F : ℕ → ℕ → ℕ) (g t : ℕ) (hx : 4 * g + 2 < s) (hy : 2 * t < s)
    (h0 : 0 < s) : ∀ (z : ℕ) (hz : z < s),
      mono (col F) ((⟨4 * g + 2, hx⟩, ⟨2 * t, hy⟩, ⟨0, h0⟩) : Cell s)
        (⟨4 * g + 2, hx⟩, ⟨2 * t, hy⟩, ⟨z, hz⟩) := by
  intro z
  induction z with
  | zero =>
    intro hz
    exact Relation.ReflTransGen.refl
  | succ z ih =>
    intro hz
    exact step_mono F _ (ih (by omega)) (Or.inr (Or.inr ⟨rfl, rfl, Or.inl rfl⟩))
      (red_col F g t z) (red_col F g t (z + 1))

/-- The wire joins its input cell on the face `y = 0` to its output cell on the face `z = 0`. -/
theorem path_TB {s : ℕ} (F : ℕ → ℕ → ℕ) (g i : ℕ) (hx0 : 4 * g < s) (hx1 : 4 * g + 1 < s)
    (hx : 4 * g + 2 < s) (hz : 2 * i < s) (hy : 2 * F g i < s) (h0 : 0 < s) :
    mono (col F) ((⟨4 * g, hx0⟩, ⟨0, h0⟩, ⟨2 * i, hz⟩) : Cell s)
      (⟨4 * g + 2, hx⟩, ⟨2 * F g i, hy⟩, ⟨0, h0⟩) := by
  have p1 := rod_path F g i hx0 hz h0 (2 * F g i) hy le_rfl
  have p2 := step_mono F (⟨4 * g + 1, hx1⟩, ⟨2 * F g i, hy⟩, ⟨2 * i, hz⟩) p1
    (Or.inl ⟨Or.inl rfl, rfl, rfl⟩) (red_rod F g i _ le_rfl) (red_step F g i _ rfl)
  have p3 := step_mono F (⟨4 * g + 2, hx⟩, ⟨2 * F g i, hy⟩, ⟨2 * i, hz⟩) p2
    (Or.inl ⟨Or.inl rfl, rfl, rfl⟩) (red_step F g i _ rfl) (red_col F g (F g i) _)
  have p4 := col_path F g (F g i) hx hy h0 (2 * i) hz
  exact Relation.ReflTransGen.trans p3 (mono_symm _ p4)

/-- The boundary partition determines the configuration. -/
theorem key {s : ℕ} (F F' : ℕ → ℕ → ℕ) (g i : ℕ) (hx : 4 * g + 2 < s) (hz : 2 * i < s)
    (hy : 2 * F g i < s)
    (h : boundaryPartition (asm (col F) : Assembly s) = boundaryPartition (asm (col F'))) :
    F' g i = F g i := by
  have h0 : 0 < s := by omega
  have hx0 : 4 * g < s := by omega
  have hx1 : 4 * g + 1 < s := by omega
  have hT : OnBoundary ((⟨4 * g, hx0⟩, ⟨0, h0⟩, ⟨2 * i, hz⟩) : Cell s) :=
    Or.inr (Or.inr (Or.inl rfl))
  have hB : OnBoundary ((⟨4 * g + 2, hx⟩, ⟨2 * F g i, hy⟩, ⟨0, h0⟩) : Cell s) :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have p : (boundaryPartition (asm (col F) : Assembly s)).r
      ⟨(⟨4 * g, hx0⟩, ⟨0, h0⟩, ⟨2 * i, hz⟩), hT⟩
      ⟨(⟨4 * g + 2, hx⟩, ⟨2 * F g i, hy⟩, ⟨0, h0⟩), hB⟩ :=
    path_TB F g i hx0 hx1 hx hz hy h0
  rw [h] at p
  have q : mono (col F') ((⟨4 * g, hx0⟩, ⟨0, h0⟩, ⟨2 * i, hz⟩) : Cell s)
      (⟨4 * g + 2, hx⟩, ⟨2 * F g i, hy⟩, ⟨0, h0⟩) := p
  have r : LabN F' (4 * g) 0 (2 * i) = LabN F' (4 * g + 2) (2 * F g i) 0 :=
    (chain_lab F' q (red_rod F' g i 0 (Nat.zero_le _))).2
  have e1 : LabN F' (4 * g) 0 (2 * i) = F' g i := by
    have c1 : ¬ (4 * g % 4 = 2) := by omega
    have d1 : 4 * g / 4 = g := by omega
    have d2 : 2 * i / 2 = i := by omega
    unfold LabN
    rw [if_neg c1, d1, d2]
  have e2 : LabN F' (4 * g + 2) (2 * F g i) 0 = F g i := by
    have c1 : (4 * g + 2) % 4 = 2 := by omega
    unfold LabN
    rw [if_pos c1]
    omega
  rw [← e1, ← e2]
  exact r

/-- The extension of a configuration to all natural numbers. -/
def ext {n : ℕ} (f : Fin n → Fin (2 * n) → Fin (2 * n)) (g i : ℕ) : ℕ :=
  if hg : g < n then (if hi : i < 2 * n then ((f ⟨g, hg⟩ ⟨i, hi⟩ : Fin (2 * n)) : ℕ) else 0)
  else 0

theorem ext_lt {n : ℕ} (hn : 0 < n) (f : Fin n → Fin (2 * n) → Fin (2 * n)) (g i : ℕ) :
    ext f g i < 2 * n := by
  unfold ext
  split_ifs
  · exact Fin.is_lt _
  · omega
  · omega

theorem ext_val {n : ℕ} (f : Fin n → Fin (2 * n) → Fin (2 * n)) (g : Fin n)
    (i : Fin (2 * n)) : ext f g i = f g i := by
  unfold ext
  rw [dif_pos g.is_lt, dif_pos i.is_lt]

theorem inj {n : ℕ} (hn : 0 < n) :
    Function.Injective (fun f : Fin n → Fin (2 * n) → Fin (2 * n) =>
      boundaryPartition (asm (col (ext f)) : Assembly (4 * n))) := by
  intro f f' h
  funext g i
  apply Fin.ext
  have hg := g.is_lt
  have hi := i.is_lt
  have hl := ext_lt hn f g i
  have k := key (s := 4 * n) (ext f) (ext f') g i (by omega) (by omega) (by omega) h
  rw [ext_val, ext_val] at k
  exact k.symm

theorem finite_setoid (α : Type) [Finite α] : Finite (Setoid α) :=
  Finite.of_injective (fun r : Setoid α => r.r) (by
    intro r1 r2 h
    obtain ⟨r1, h1⟩ := r1
    obtain ⟨r2, h2⟩ := r2
    dsimp only at h
    subst h
    rfl)

theorem count {n : ℕ} (hn : 0 < n) : ((2 * n) ^ (2 * n)) ^ n ≤ c (4 * n) := by
  have hfin : Finite (Setoid (Boundary (4 * n))) := finite_setoid _
  have h1 := Set.ncard_range_of_injective (inj hn)
  have h2 : Set.range (fun f : Fin n → Fin (2 * n) → Fin (2 * n) =>
      boundaryPartition (asm (col (ext f)) : Assembly (4 * n))) ⊆
      Set.range (boundaryPartition (s := 4 * n)) := by
    rintro _ ⟨f, rfl⟩
    exact ⟨_, rfl⟩
  have h3 := Set.ncard_le_ncard h2 (Set.toFinite _)
  rw [h1] at h3
  have h4 : Nat.card (Fin n → Fin (2 * n) → Fin (2 * n)) = ((2 * n) ^ (2 * n)) ^ n := by
    simp [Nat.card_eq_fintype_card]
  rw [h4] at h3
  exact h3

theorem not_main : ¬ (∃ M : ℕ, ∀ s : ℕ, c s ≤ M ^ (s ^ 2)) := by
  rintro ⟨M, hM⟩
  obtain ⟨n, hn, h3⟩ : ∃ n : ℕ, 0 < n ∧ M ^ 8 < 2 * n := by
    refine ⟨(M + 1) ^ 8, by positivity, ?_⟩
    have h : M ^ 8 ≤ (M + 1) ^ 8 := Nat.pow_le_pow_left (Nat.le_add_right M 1) 8
    have h' : 0 < (M + 1) ^ 8 := by positivity
    omega
  have h1 := hM (4 * n)
  have h2 := count hn
  have h4 : M ^ ((4 * n) ^ 2) = ((M ^ 8) ^ (2 * n)) ^ n := by
    rw [← pow_mul, ← pow_mul]
    congr 1
    ring
  have h5 : ((M ^ 8) ^ (2 * n)) ^ n < ((2 * n) ^ (2 * n)) ^ n :=
    Nat.pow_lt_pow_left (Nat.pow_lt_pow_left h3 (by omega)) (by omega)
  rw [h4] at h1
  exact absurd (lt_of_lt_of_le h5 (le_trans h2 h1)) (lt_irrefl _)

end LabA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_53295.main) := LabA.not_main
