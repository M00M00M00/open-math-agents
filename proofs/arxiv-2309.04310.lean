import OMAStatements.S_arxiv_2309_04310
import Mathlib

open OMA.S_arxiv_2309_04310

private lemma OMA.spike_self {A : Type} (x u v : A) : spike x u v x = v := by
  unfold OMA.S_arxiv_2309_04310.spike
  exact if_pos rfl

private lemma OMA.spike_ne {A : Type} (x u v a : A) (h : a ≠ x) : spike x u v a = u := by
  unfold OMA.S_arxiv_2309_04310.spike
  exact if_neg h

private lemma OMA.poly_compat {A : Type} (ops : Operations A) (c : Congruence ops) {p : A → A}
    (hp : UnaryPolynomial ops p) : ∀ a b : A, c.eqv.r a b → c.eqv.r (p a) (p b) := by
  induction hp with
  | @seed f hf =>
    intro a b hab
    rw [Set.mem_singleton_iff] at hf
    subst hf
    exact hab
  | constant a0 =>
    intro a b _
    exact c.eqv.iseqv.refl a0
  | @apply n o ho f hf ih =>
    intro a b hab
    exact c.compatible ho (fun i => f i a) (fun i => f i b) (fun i => ih i a b hab)

private lemma OMA.poly_restrict {A : Type} (ops : Operations A) (S : Set A) {p : A → A}
    (hp : UnaryPolynomial ops p) :
    Generated ops ({Subtype.val} : Set (S → A)) (fun a => p a.val) := by
  induction hp with
  | @seed f hf =>
    rw [Set.mem_singleton_iff] at hf
    subst hf
    exact Generated.seed (Set.mem_singleton _)
  | constant a0 => exact Generated.constant a0
  | @apply n o ho f hf ih => exact Generated.apply ho (fun i (a : S) => f i a.val) ih

private lemma OMA.poly_extend {A : Type} (ops : Operations A) (S : Set A) {g : S → A}
    (hg : Generated ops ({Subtype.val} : Set (S → A)) g) :
    ∃ r : A → A, UnaryPolynomial ops r ∧ ∀ a : S, r a.val = g a := by
  induction hg with
  | @seed f hf =>
    rw [Set.mem_singleton_iff] at hf
    subst hf
    exact ⟨id, Generated.seed (Set.mem_singleton _), fun a => rfl⟩
  | constant a0 => exact ⟨fun _ => a0, Generated.constant a0, fun a => rfl⟩
  | @apply n o ho f hf ih =>
    choose r hr hrv using ih
    refine ⟨fun x => o (fun i => r i x), Generated.apply ho r hr, fun a => ?_⟩
    show o (fun i => r i a.val) = o (fun i => f i a)
    congr 1
    funext i
    exact hrv i a

private lemma OMA.poly_comp3 {A : Type} (ops : Operations A) {m : (Fin 3 → A) → A}
    (hm : Generated ops (Set.range (fun i : Fin 3 => fun x : Fin 3 → A => x i)) m)
    (q : Fin 3 → A → A) (hq : ∀ i, UnaryPolynomial ops (q i)) :
    UnaryPolynomial ops (fun a => m (fun i => q i a)) := by
  induction hm with
  | @seed f hf =>
    obtain ⟨i, rfl⟩ := hf
    exact hq i
  | constant a0 => exact Generated.constant a0
  | @apply n o ho f hf ih => exact Generated.apply ho (fun j a => f j (fun i => q i a)) ih

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_04310.main := by
  intro A _ ops hmal
  classical
  constructor
  · intro hstrict x u v
    have hcompat : ∀ a ∈ Finset.univ.filter (fun a => a ∈ TripleDomain ops x u v),
        ∀ b ∈ Finset.univ.filter (fun a => a ∈ TripleDomain ops x u v),
        Principal ops a b (spike x u v a) (spike x u v b) := by
      intro a ha b hb c hc
      have ha' : a ∈ TripleDomain ops x u v := (Finset.mem_filter.mp ha).2
      have hb' : b ∈ TripleDomain ops x u v := (Finset.mem_filter.mp hb).2
      by_cases hax : a = x
      · by_cases hbx : b = x
        · rw [hax, hbx]
        · rw [hax, OMA.spike_self, OMA.spike_ne x u v b hbx]
          rw [hax] at hc
          rcases hb' with h | h
          · exact absurd h hbx
          · exact c.eqv.iseqv.symm (h c hc)
      · by_cases hbx : b = x
        · rw [hbx, OMA.spike_self, OMA.spike_ne x u v a hax]
          rw [hbx] at hc
          rcases ha' with h | h
          · exact absurd h hax
          · exact h c (c.eqv.iseqv.symm hc)
        · rw [OMA.spike_ne x u v a hax, OMA.spike_ne x u v b hbx]
    obtain ⟨p, hp, hpv⟩ := hstrict _ (spike x u v) hcompat
    have hres := OMA.poly_restrict ops (TripleDomain ops x u v) hp
    have heq : (fun a : TripleDomain ops x u v => p a.val) = (fun a => spike x u v a.val) := by
      funext a
      exact hpv a.val (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.property⟩)
    rw [heq] at hres
    exact hres
  · intro htest D f
    induction D using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨id, Generated.seed (Set.mem_singleton _), by simp⟩
    | insert x D' hx ih =>
      intro hf
      obtain ⟨q, hq, hqv⟩ := ih (fun a ha b hb =>
        hf a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb))
      obtain ⟨m, hm, hm1, hm2⟩ := hmal
      obtain ⟨r, hr, hrv⟩ :=
        OMA.poly_extend ops (TripleDomain ops x (q x) (f x)) (htest x (q x) (f x))
      have hrx : r x = f x := by
        have h := hrv ⟨x, Or.inl rfl⟩
        rw [OMA.spike_self] at h
        exact h
      have hrD : ∀ a ∈ D', r a = q x := by
        intro a ha
        have hax : a ≠ x := fun h => hx (h ▸ ha)
        have hmem : a ∈ TripleDomain ops x (q x) (f x) := by
          refine Or.inr ?_
          intro c hc
          have h1 : c.eqv.r (q x) (q a) := OMA.poly_compat ops c hq x a hc
          have h2 : c.eqv.r (f a) (f x) :=
            hf a (Finset.mem_insert_of_mem ha) x (Finset.mem_insert_self x D') c
              (c.eqv.iseqv.symm hc)
          rw [hqv a ha] at h1
          exact c.eqv.iseqv.trans h1 h2
        have h := hrv ⟨a, hmem⟩
        rw [OMA.spike_ne x (q x) (f x) a hax] at h
        exact h
      have hkey : ∀ a, (fun i => (![q, fun _ => q x, r] : Fin 3 → A → A) i a) =
          ![q a, q x, r a] := by
        intro a
        funext i
        fin_cases i <;> rfl
      refine ⟨fun a => m (fun i => (![q, fun _ => q x, r] : Fin 3 → A → A) i a),
        OMA.poly_comp3 ops hm (![q, fun _ => q x, r] : Fin 3 → A → A) ?_, ?_⟩
      · intro i
        fin_cases i
        · exact hq
        · exact Generated.constant (q x)
        · exact hr
      · intro a ha
        show m (fun i => (![q, fun _ => q x, r] : Fin 3 → A → A) i a) = f a
        rw [hkey a]
        rcases Finset.mem_insert.mp ha with h | h
        · rw [h, hrx]
          exact hm2 (f x) (q x)
        · rw [hrD a h, hqv a h]
          exact hm1 (f a) (q x)
