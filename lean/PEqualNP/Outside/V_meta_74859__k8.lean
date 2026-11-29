import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

-- Lower half by gate elimination: gate_elim_one, gate_elim_two and relabel_size (namespace Bow below)
-- are copied from the merged proof L_meta_10526 (its namespace Bow); the leaves are LRAT refutations
-- of PEqualNP.Library.LRAT.LinkN2.enc2 checked by checkW2, the library checker with the unit literal
-- of each hint found by the checker.
namespace PEqualNP.Outside.V_meta_74859__k8

namespace Bow
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool
def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w
theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]
theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp
theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]
theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]
def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2
theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]
theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp
theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp
def gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅
theorem mem_foldr_union {n : ℕ} (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]
theorem mem_gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _
def suppsFrom {n : ℕ} (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L
def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}
def Agree {n : ℕ} (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false
theorem agree_wiresFrom {n : ℕ} (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (suppsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [gateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq] at hj
      rw [h1, getD_snoc_eq, h2, getD_snoc_eq]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((mem_gateSupp L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj
theorem agree_inputs {n : ℕ} (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
def Cnt {n : ℕ} (t : ℕ) (L : List (Finset (Fin n))) : Prop :=
  ∀ W : Finset ℕ, (W.biUnion fun j => L.getD j ∅).card ≤ t + W.card
theorem cnt_inputs {n : ℕ} : Cnt 0 (inputSupps n) := by
  intro W
  refine le_trans Finset.card_biUnion_le ?_
  rw [zero_add, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro j _
  by_cases hjn : j < n
  · simp [inputSupps, hjn]
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp
theorem cnt_step {n : ℕ} (t : ℕ) (L : List (Finset (Fin n))) (g : Gate) (hg : g.inputs.length ≤ 2)
    (h : Cnt t L) : Cnt (t + 1) (L ++ [gateSupp L g]) := by
  intro W
  by_cases hW : L.length ∈ W
  · have hsub : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        ⊆ ((W.erase L.length ∪ g.inputs.toFinset).biUnion fun j => L.getD j ∅) := by
      intro i hi
      rw [Finset.mem_biUnion] at hi ⊢
      obtain ⟨j, hjW, hij⟩ := hi
      by_cases hjl : j = L.length
      · subst hjl
        rw [getD_snoc_eq] at hij
        obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g i).1 hij
        exact ⟨a, Finset.mem_union_right _ (List.mem_toFinset.2 ha), hia⟩
      · rw [getD_snoc_ne _ _ _ _ hjl] at hij
        exact ⟨j, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hjl, hjW⟩), hij⟩
    have hc1 : (W.erase L.length ∪ g.inputs.toFinset).card ≤ (W.card - 1) + 2 := by
      refine le_trans (Finset.card_union_le _ _) ?_
      rw [Finset.card_erase_of_mem hW]
      exact Nat.add_le_add_left (le_trans (List.toFinset_card_le _) hg) _
    have hWpos : 1 ≤ W.card := Finset.card_pos.2 ⟨_, hW⟩
    have := h (W.erase L.length ∪ g.inputs.toFinset)
    have := Finset.card_le_card hsub
    omega
  · have heq : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        = (W.biUnion fun j => L.getD j ∅) := by
      apply Finset.biUnion_congr rfl
      intro j hj
      exact getD_snoc_ne _ _ _ _ (fun e => hW (e ▸ hj))
    rw [heq]
    have := h W
    omega
theorem cnt_suppsFrom {n : ℕ} (gs : List Gate) : ∀ (t : ℕ) (L : List (Finset (Fin n))),
    (∀ g ∈ gs, Ok g) → Cnt t L → Cnt (t + gs.length) (suppsFrom gs L) := by
  induction gs with
  | nil => intro t L _ h; exact h
  | cons g gs ih =>
    intro t L hok h
    have := ih (t + 1) (L ++ [gateSupp L g]) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
      (cnt_step t L g (hok g List.mem_cons_self).2 h)
    rw [List.length_cons, show t + (gs.length + 1) = t + 1 + gs.length by omega]
    exact this
theorem dep_lower_set (n : ℕ) (f : (Fin n → Bool) → Bool) (T : Finset (Fin n))
    (hdep : ∀ i ∈ T, ∃ x : Fin n → Bool, f (Function.update x i (!x i)) ≠ f x)
    (s : ℕ) (h : HasCircuitSize n f s) : T.card ≤ s + 1 := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set S := (suppsFrom C.gates (inputSupps n)).getD C.output ∅ with hS
  have hall : T ⊆ S := by
    intro i hiT
    by_contra hi
    obtain ⟨x, hx⟩ := hdep i hiT
    apply hx
    have hag := (agree_wiresFrom (Function.update x i (!x i)) x C.gates _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ i := fun e => hi (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hev, ← hev]
    exact hag
  have hc := cnt_suppsFrom C.gates 0 (inputSupps n) ok cnt_inputs {C.output}
  simp only [Finset.singleton_biUnion, Finset.card_singleton, zero_add] at hc
  rw [← hS] at hc
  have := Finset.card_le_card hall
  omega
def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g
theorem normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]
def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)
theorem normGate_nok (g : Gate) (h : Ok g) : NOk (normGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [normGate] <;> omega
theorem wiresFrom_norm (gs : List Gate) : ∀ w : List Bool,
    wiresFrom (gs.map normGate) w = wiresFrom gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : wiresFrom ((g :: gs).map normGate) w = wiresFrom (gs.map normGate)
        (w ++ [(normGate g).op.eval ((normGate g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [s1, s2, normGate_eval, ih]
abbrev Stat := Sum Bool ℕ
def statVal (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false
def statValid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m
def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)
def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)
def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)
def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)
def CleanG (m : ℕ) (g : Gate) : Prop :=
  (g.op = GateOp.not ∧ ∃ j, j < m ∧ g.inputs = [j]) ∨
  ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ j k, j < m ∧ k < m ∧ g.inputs = [j, k])
theorem cleanG_lt {m : ℕ} {g : Gate} (h : CleanG m g) : ∀ a ∈ g.inputs, a < m := by
  rcases h with ⟨_, j, hj, hin⟩ | ⟨_, j, k, hj, hk, hin⟩
  · intro a ha; simp [hin] at ha; omega
  · intro a ha; simp [hin] at ha; rcases ha with rfl | rfl <;> omega
def CleanL (n : ℕ) (gs : List Gate) : Prop :=
  ∀ p g, gs[p]? = some g → CleanG (n + p) g
theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; simp [Ok])
  · simp at hg
  · simp at hg
theorem simplify_clean (op : GateOp) (m : ℕ) (ins : List Stat)
    (hv : ∀ s ∈ ins, statValid m s) :
    ∀ g ∈ (simplify op m ins).1, CleanG m g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg
    subst hg
    exact Or.inr ⟨Or.inl rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg
    subst hg
    exact Or.inr ⟨Or.inr rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;> simp [simpNot] at hg
    subst hg
    exact Or.inl ⟨rfl, _, hv (Sum.inr _) (by simp), rfl⟩
  · simp at hg
  · simp at hg
theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Sum.inl c ∈ ins) :
    (simplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]
theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, statValid w.length s) :
    statValid (w.length + (simplify op w.length ins).1.toList.length) (simplify op w.length ins).2 ∧
    statVal (wiresFrom (simplify op w.length ins).1.toList w) (simplify op w.length ins).2
      = op.eval (ins.map (statVal w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, statValid, statVal, GateOp.eval, wiresFrom]
def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)
def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc
theorem elim_cons (n : ℕ) (g : Gate) (gs : List Gate) (acc : List Stat × List Gate) :
    elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
theorem elim_append (n : ℕ) (pre post : List Gate) (acc : List Stat × List Gate) :
    elim n (pre ++ post) acc = elim n post (elim n pre acc) := by
  simp [elim, List.foldl_append]
theorem elim_fst_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).1.length = acc.1.length + gs.length := by
  induction gs with
  | nil => intro acc; rfl
  | cons g gs ih =>
    intro acc
    rw [elim_cons, ih]
    simp only [elimStep, List.length_append, List.length_cons, List.length_nil]
    omega
theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    rw [elim_cons, ih (elimStep n acc g) (by simp [elimStep]; omega)]
    exact getD_snoc_ne _ _ _ _ (by omega)
theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp
theorem elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (elimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplify_ok _ _ _ g' (by simpa using h1)
theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
      omega
    rw [elim_cons, List.length_cons]; omega
theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Sum.inl false) = Sum.inl c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    rw [elim_cons, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
        rw [hnone]; simp
      have := elim_len n gs (elimStep n acc g)
      omega
    · have hex' : ∃ g' ∈ gs, k ∈ g'.inputs := by
        obtain ⟨g', hg', hk'⟩ := hex
        rcases List.mem_cons.1 hg' with rfl | h
        · exact absurd hk' hkg
        · exact ⟨g', h, hk'⟩
      have h1 := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [elimStep]; omega)
        (by
          obtain ⟨c, hc⟩ := hc
          refine ⟨c, ?_⟩
          simp only [elimStep]
          rw [getD_snoc_ne _ _ _ _ (by omega)]; exact hc)
        hex'
      have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
        omega
      omega
theorem statValid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, statValid m s → statValid m' s
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h
theorem statVal_append (w t : List Bool) : ∀ s : Stat, statValid w.length s →
    statVal (w ++ t) s = statVal w s
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj
def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    statVal (wiresFrom acc.2 y) (acc.1.getD i (Sum.inl false)) = w.getD i false
theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (statVal w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, _⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show statValid (n + (acc.2 ++ r.1.toList).length) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) ∧
      statVal (wiresFrom (acc.2 ++ r.1.toList) y) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨statValid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, statVal_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2
theorem elim_clean (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, Ok g) → (∀ i, statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false))) →
    CleanL n acc.2 → CleanL n (elim n gs acc).2 := by
  induction gs with
  | nil => intro acc _ _ hc; exact hc
  | cons g gs ih =>
    intro acc hok hv hc
    have hstep := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    apply hstep
    · intro i
      set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
      have hgok := hok g List.mem_cons_self
      have hs := simplify_sound g.op hgok.1 (List.replicate (n + acc.2.length) false) ins
        (by simpa [hins] using hgok.2)
        (by
          intro s hs
          obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
          simpa using hv a)
      simp only [List.length_replicate] at hs
      show statValid (n + (acc.2 ++ _).length) ((acc.1 ++ [_]).getD i (Sum.inl false))
      rw [List.length_append, ← Nat.add_assoc]
      by_cases hil : i = acc.1.length
      · subst hil; rw [getD_snoc_eq]; exact hs.1
      · rw [getD_snoc_ne _ _ _ _ hil]; exact statValid_mono (by omega) _ (hv i)
    · intro p g' hp
      simp only [elimStep] at hp
      by_cases hlt : p < acc.2.length
      · rw [List.getElem?_append_left hlt] at hp
        exact hc p g' hp
      · rw [List.getElem?_append_right (by omega)] at hp
        set r := simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false)) with hr
        cases ho : r.1 with
        | none => simp [ho] at hp
        | some g0 =>
          rw [ho] at hp
          have hp0 : p - acc.2.length = 0 := by
            have := (List.getElem?_eq_some_iff.1 hp).1
            simp at this; omega
          have hpeq : p = acc.2.length := by omega
          rw [hp0] at hp
          simp at hp
          subst hp
          rw [hpeq]
          exact simplify_clean g.op (n + acc.2.length) _ (by
            intro s hs
            obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
            exact hv a) g0 (by rw [← hr, ho]; rfl)
def initStats (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => Sum.inr (i : ℕ)) ++ [Sum.inl b]
theorem initStats_last (n : ℕ) (b : Bool) :
    (initStats n b).getD n (Sum.inl false) = Sum.inl b :=
  getD_snoc_len _ _ _ _ (by simp)
theorem inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStats n b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => (Sum.inr (i : ℕ) : Stat))).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStats]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStats]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, statValid, statVal, wiresFrom]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      exact ⟨trivial, rfl⟩
theorem ofFn_snoc (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool) = List.ofFn y ++ [b] := by
  rw [List.ofFn_succ']
  simp
theorem supp_noread (n : ℕ) (gs : List Gate) : ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, n ∉ g.inputs) → (∀ j : ℕ, j ≠ n → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, j ≠ n → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj
theorem inputSupps_getD (m j : ℕ) (h : j < m) :
    (inputSupps m).getD j ∅ = {⟨j, h⟩} := by
  simp [inputSupps, h]
theorem inputSupps_noread (n : ℕ) : ∀ j : ℕ, j ≠ n →
    Fin.last n ∉ (inputSupps (n + 1)).getD j ∅ := by
  intro j hj
  by_cases hlt : j < n + 1
  · have e : (inputSupps (n + 1)).getD j ∅ = {⟨j, hlt⟩} := inputSupps_getD (n + 1) j hlt
    rw [e, Finset.mem_singleton]
    intro e'
    exact hj (by have := congrArg Fin.val e'; simpa using this.symm)
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp
theorem gate_elim_one (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (b : Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ s', s' + 1 ≤ s ∧ HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s' := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set gs := C.gates.map normGate with hgs
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  set acc := elim n gs (initStats n b, []) with hacc
  have hinv : ∀ y : Fin n → Bool,
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool))) acc := by
    intro y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ y : Fin n → Bool,
      statVal (wiresFrom acc.2 (List.ofFn y)) (acc.1.getD C.output (Sum.inl false))
        = f (Fin.snoc y b) := by
    intro y
    rw [((hinv y).2 C.output).2, hevg]
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | inr j =>
    have hlen : acc.2.length + 1 ≤ s := by
      by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
      · have := elim_len_lt n n gs (initStats n b, []) hnok (by simp [initStats])
          ⟨b, getD_snoc_len _ _ _ _ (by simp)⟩ hread
        rw [← hacc] at this
        have hl : gs.length = C.gates.length := by simp [hgs]
        simp only [List.length_nil, zero_add] at this
        omega
      · exfalso
        push Not at hread
        have hout : C.output ≠ n := by
          intro e
          rw [e, hacc, elim_getD n n _ gs _ (by simp [initStats])] at hst
          have hb : (initStats n b).getD n (Sum.inl false) = Sum.inl b :=
            getD_snoc_len _ _ _ _ (by simp)
          rw [show ((initStats n b, ([] : List Gate))).1 = initStats n b from rfl, hb] at hst
          cases hst
        obtain ⟨x, hx⟩ := hdep
        apply hx
        have hns := supp_noread n gs (inputSupps (n + 1)) hread (inputSupps_noread n) C.output hout
        have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
          (agree_inputs _ _)).2.2 C.output (by
            intro k hk
            have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
            simp [Function.update_of_ne this])
        rw [← hevg, ← hevg]
        exact hag
    refine ⟨acc.2.length, hlen, ⟨acc.2, j⟩, elim_ok n gs _ (by simp), le_refl _, ?_⟩
    intro y
    have := hval y
    rw [hst] at this
    exact this
theorem simplify_const (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (b : Bool)
    (hand : op = GateOp.and → b = false) (hor : op = GateOp.or → b = true)
    (hc : Sum.inl b ∈ ins) : ∃ c, (simplify op m ins).2 = Sum.inl c := by
  rcases hop with rfl | rfl | rfl
  · have := hand rfl
    subst this
    rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
      simp_all [simplify, simpAnd]
  · have := hor rfl
    subst this
    rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨d, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]
theorem elimStep_none (n : ℕ) (acc : List Stat × List Gate) (g : Gate) (hg : NOk g) (k : ℕ)
    (hk : k ∈ g.inputs) (c : Bool) (hc : acc.1.getD k (Sum.inl false) = Sum.inl c) :
    (elimStep n acc g).2.length = acc.2.length := by
  have hnone : (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
    apply simplify_count
    · exact hg.1.1
    · simpa using hg.1.2
    · intro h; simpa using hg.2 h
    · exact ⟨c, List.mem_map.2 ⟨k, hk, hc⟩⟩
  show (acc.2 ++ (simplify g.op (n + acc.2.length)
    (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
  rw [hnone]; simp
def fixBit (g : Gate) : Bool :=
  match g.op with
  | GateOp.or => true
  | _ => false
theorem elimStep_const (n : ℕ) (acc : List Stat × List Gate) (g : Gate) (hg : NOk g) (k : ℕ)
    (hk : k ∈ g.inputs) (hc : acc.1.getD k (Sum.inl false) = Sum.inl (fixBit g)) :
    ∃ c, (elimStep n acc g).1.getD acc.1.length (Sum.inl false) = Sum.inl c := by
  have e : (elimStep n acc g).1.getD acc.1.length (Sum.inl false)
      = (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2 := getD_snoc_eq _ _ _
  rw [e]
  apply simplify_const _ _ _ hg.1.1 (by simpa using hg.1.2) (fun h => by simpa using hg.2 h)
    (fixBit g)
  · intro h; simp [fixBit, h]
  · intro h; simp [fixBit, h]
  · exact List.mem_map.2 ⟨k, hk, hc⟩
theorem suppsFrom_append {n : ℕ} (pre post : List Gate) (L : List (Finset (Fin n))) :
    suppsFrom (pre ++ post) L = suppsFrom post (suppsFrom pre L) := by
  simp [suppsFrom, List.foldl_append]
theorem length_suppsFrom {n : ℕ} (gs : List Gate) : ∀ L : List (Finset (Fin n)),
    (suppsFrom gs L).length = L.length + gs.length := by
  induction gs with
  | nil => intro L; rfl
  | cons g gs ih =>
    intro L
    have h : suppsFrom (g :: gs) L = suppsFrom gs (L ++ [gateSupp L g]) := rfl
    rw [h, ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
theorem supp_noreadD (n : ℕ) (D : ℕ → Prop) (gs : List Gate) :
    ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, ∀ a ∈ g.inputs, ¬ D a) → (∀ j : ℕ, ¬ D j → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, ¬ D j → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (hno g List.mem_cons_self a ha) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj
theorem two_saved (n : ℕ) (gs : List Gate) (hnok : ∀ g ∈ gs, NOk g) (o : ℕ)
    (hdep : Fin.last n ∈ (suppsFrom gs (inputSupps (n + 1))).getD o ∅)
    (hout : ∀ b c, (elim n gs (initStats n b, [])).1.getD o (Sum.inl false) ≠ Sum.inl c) :
    ∃ b, (elim n gs (initStats n b, [])).2.length + 2 ≤ gs.length := by
  have hon : o ≠ n := by
    intro e
    apply hout false false
    rw [e, elim_getD n n _ gs _ (by simp [initStats])]
    exact initStats_last n false
  by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
  swap
  · exfalso
    push Not at hread
    exact supp_noread n gs (inputSupps (n + 1)) hread (inputSupps_noread n) o hon hdep
  obtain ⟨g, hg, hng⟩ := hread
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hg
  have hgn : NOk g := hnok g hg
  have hpren : ∀ g' ∈ pre, NOk g' := fun g' h => hnok g' (List.mem_append_left _ h)
  have hpostn : ∀ g' ∈ post, NOk g' :=
    fun g' h => hnok g' (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  have hsplit : ∀ b, elim n (pre ++ g :: post) (initStats n b, [])
      = elim n post (elimStep n (elim n pre (initStats n b, [])) g) :=
    fun b => by rw [elim_append, elim_cons]
  have hAn : ∀ b, (elim n pre (initStats n b, [])).1.getD n (Sum.inl false) = Sum.inl b := by
    intro b
    rw [elim_getD n n _ pre _ (by simp [initStats])]
    exact initStats_last n b
  have hAl : ∀ b, (elim n pre (initStats n b, [])).1.length = n + 1 + pre.length := by
    intro b
    rw [elim_fst_len]
    simp [initStats]
  have hA2 : ∀ b, (elim n pre (initStats n b, [])).2.length ≤ 0 + pre.length :=
    fun b => elim_len n pre (initStats n b, [])
  have hB2 := fun b => elimStep_none n (elim n pre (initStats n b, [])) g hgn n hng b (hAn b)
  have hBl : ∀ b, (elimStep n (elim n pre (initStats n b, [])) g).1.length
      = n + 1 + pre.length + 1 := by
    intro b
    simp [elimStep, hAl b]
  have hBn : ∀ b, (elimStep n (elim n pre (initStats n b, [])) g).1.getD n (Sum.inl false)
      = Sum.inl b := by
    intro b
    show ((elim n pre (initStats n b, [])).1 ++ [_]).getD n _ = _
    rw [getD_snoc_ne _ _ _ _ (by rw [hAl b]; omega)]
    exact hAn b
  have hF := fun b => elim_len n post (elimStep n (elim n pre (initStats n b, [])) g)
  have hlen : (pre ++ g :: post).length = pre.length + post.length + 1 := by
    simp only [List.length_append, List.length_cons]; omega
  by_cases h1 : ∃ g' ∈ pre, n ∈ g'.inputs
  · refine ⟨false, ?_⟩
    have a1 : (elim n pre (initStats n false, [])).2.length + 1 ≤ 0 + pre.length :=
      elim_len_lt n n pre (initStats n false, []) hpren (by simp [initStats])
        ⟨false, initStats_last n false⟩ h1
    have := hF false
    have := hB2 false
    rw [hsplit, hlen]
    omega
  by_cases h2 : ∃ g' ∈ post, n ∈ g'.inputs
  · refine ⟨false, ?_⟩
    have a1 := elim_len_lt n n post (elimStep n (elim n pre (initStats n false, [])) g) hpostn
      (by rw [hBl]; omega) ⟨false, hBn false⟩ h2
    have := hA2 false
    have := hB2 false
    rw [hsplit, hlen]
    omega
  obtain ⟨c, hc⟩ := elimStep_const n (elim n pre (initStats n (fixBit g), [])) g hgn n hng
    (hAn (fixBit g))
  rw [hAl (fixBit g)] at hc
  refine ⟨fixBit g, ?_⟩
  by_cases h3 : ∃ g' ∈ post, (n + 1 + pre.length) ∈ g'.inputs
  · have a1 := elim_len_lt n (n + 1 + pre.length) post
      (elimStep n (elim n pre (initStats n (fixBit g), [])) g) hpostn
      (by rw [hBl]; omega) ⟨c, hc⟩ h3
    have := hA2 (fixBit g)
    have := hB2 (fixBit g)
    rw [hsplit, hlen]
    omega
  · exfalso
    have hom : o ≠ n + 1 + pre.length := by
      intro e
      apply hout (fixBit g) c
      rw [hsplit, e, elim_getD n _ _ post _ (by rw [hBl]; omega)]
      exact hc
    push Not at h1 h2 h3
    have hs : suppsFrom (pre ++ g :: post) (inputSupps (n + 1))
        = suppsFrom post (suppsFrom pre (inputSupps (n + 1))
          ++ [gateSupp (suppsFrom pre (inputSupps (n + 1))) g]) := by
      rw [suppsFrom_append]; rfl
    rw [hs] at hdep
    have hL := supp_noread n pre (inputSupps (n + 1)) h1 (inputSupps_noread n)
    have hLl : (suppsFrom pre (inputSupps (n + 1))).length = n + 1 + pre.length := by
      rw [length_suppsFrom]
      simp [inputSupps]
    refine supp_noreadD n (fun j => j = n ∨ j = n + 1 + pre.length) post _ ?_ ?_ o
      (by simp [hon, hom]) hdep
    · intro g' hg' a ha hD
      rcases hD with rfl | rfl
      · exact h2 g' hg' ha
      · exact h3 g' hg' ha
    · intro j hj
      have hj' : j ≠ n ∧ j ≠ n + 1 + pre.length := by
        constructor
        · exact fun e => hj (Or.inl e)
        · exact fun e => hj (Or.inr e)
      rw [getD_snoc_ne _ _ _ _ (by rw [hLl]; exact hj'.2)]
      exact hL j hj'.1
theorem gate_elim_two (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∀ b : Bool, ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ (b : Bool) (s' : ℕ), s' + 2 ≤ s ∧
      HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s' := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set gs := C.gates.map normGate with hgs
  have hl : gs.length = C.gates.length := by simp [hgs]
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  have hinv : ∀ (b : Bool) (y : Fin n → Bool),
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool)))
        (elim n gs (initStats n b, [])) := by
    intro b y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ (b : Bool) (y : Fin n → Bool),
      statVal (wiresFrom (elim n gs (initStats n b, [])).2 (List.ofFn y))
        ((elim n gs (initStats n b, [])).1.getD C.output (Sum.inl false)) = f (Fin.snoc y b) := by
    intro b y
    rw [((hinv b y).2 C.output).2, hevg]
  have hout : ∀ b c,
      (elim n gs (initStats n b, [])).1.getD C.output (Sum.inl false) ≠ Sum.inl c := by
    intro b c hst
    obtain ⟨y, y', hne⟩ := hnc b
    apply hne
    rw [← hval b y, ← hval b y', hst]; rfl
  have hsupp : Fin.last n ∈ (suppsFrom gs (inputSupps (n + 1))).getD C.output ∅ := by
    by_contra hns
    obtain ⟨x, hx⟩ := hdep
    apply hx
    have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hevg, ← hevg]
    exact hag
  obtain ⟨b, hb⟩ := two_saved n gs hnok C.output hsupp hout
  cases hst : (elim n gs (initStats n b, [])).1.getD C.output (Sum.inl false) with
  | inl c => exact absurd hst (hout b c)
  | inr j =>
    refine ⟨b, (elim n gs (initStats n b, [])).2.length, by omega,
      ⟨(elim n gs (initStats n b, [])).2, j⟩, elim_ok n gs _ (by simp), le_refl _, ?_⟩
    intro y
    have := hval b y
    rw [hst] at this
    exact this
def wmap (n m : ℕ) (π : Fin n → Fin m) (w : ℕ) : ℕ :=
  if h : w < n then (π ⟨w, h⟩ : ℕ) else w - n + m
def relGate (n m : ℕ) (π : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wmap n m π)⟩
def relabel (n m : ℕ) (π : Fin n → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (relGate n m π), wmap n m π C.output⟩
def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
def Rel (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) : Prop :=
  n ≤ W.length ∧ W'.length + n = W.length + m ∧
    ∀ w : ℕ, W'.getD (wmap n m π w) false = W.getD w false
theorem rel_step (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) (g : Gate)
    (h : Rel n m π W W') : Rel n m π (step W g) (step W' (relGate n m π g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : (relGate n m π g).op.eval
      ((relGate n m π g).inputs.map fun i => W'.getD i false)
      = g.op.eval (g.inputs.map fun i => W.getD i false) := by
    simp only [relGate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [step]; omega, by simp [step]; omega, ?_⟩
  intro w
  simp only [step, hv]
  rcases Nat.lt_trichotomy w W.length with hw | hw | hw
  · have hlt : wmap n m π w < W'.length := by
      unfold wmap
      split
      · have := (π ⟨w, by assumption⟩).2; omega
      · omega
    rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ hw]
    exact h3 w
  · have he : wmap n m π w = W'.length := by
      unfold wmap
      split
      · omega
      · omega
    rw [he, hw, getD_snoc_eq, getD_snoc_eq]
  · have hge : W'.length + 1 ≤ wmap n m π w := by
      unfold wmap
      split
      · omega
      · omega
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
theorem rel_fold (n m : ℕ) (π : Fin n → Fin m) (gs : List Gate) :
    ∀ W W' : List Bool, Rel n m π W W' →
      Rel n m π (gs.foldl step W) ((gs.map (relGate n m π)).foldl step W') := by
  induction gs with
  | nil => intro W W' h; exact h
  | cons g gs ih =>
    intro W W' h
    exact ih _ _ (rel_step n m π W W' g h)
theorem rel_init (n m : ℕ) (π : Fin n → Fin m) (x : Fin m → Bool) :
    Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x) := by
  refine ⟨by simp, by simp; omega, ?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simpa using hw)]
    simp
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]
theorem relabel_size {n m : ℕ} (π : Fin n → Fin m) (h : (Fin n → Bool) → Bool) (s : ℕ)
    (hc : HasCircuitSize n h s) : HasCircuitSize m (fun x => h (x ∘ π)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := hc
  refine ⟨relabel n m π C, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact ⟨(ok g0 hg0).1, by simpa [relGate] using (ok g0 hg0).2⟩
  · simpa [relabel, Circuit.size] using hsz
  · intro x
    show _ = h (x ∘ π)
    rw [← hev (x ∘ π)]
    have := (rel_fold n m π C.gates _ _ (rel_init n m π x)).2.2 C.output
    exact this
theorem snoc_swap (n : ℕ) (p : Fin (n + 1)) (x : Fin (n + 1) → Bool) (b : Bool) :
    (Fin.snoc (fun j : Fin n => x (Equiv.swap p (Fin.last n) j.castSucc)) b :
        Fin (n + 1) → Bool) ∘ (Equiv.swap p (Fin.last n))
      = Function.update x p b := by
  funext j
  simp only [Function.comp_apply]
  by_cases hj : j = p
  · subst hj
    rw [Equiv.swap_apply_left, Fin.snoc_last, Function.update_self]
  · have hl : Equiv.swap p (Fin.last n) j ≠ Fin.last n := by
      intro e
      apply hj
      have := congrArg (Equiv.swap p (Fin.last n)) e
      rwa [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
    obtain ⟨t, ht⟩ := Fin.exists_castSucc_eq.2 hl
    rw [← ht, Fin.snoc_castSucc, ht, Equiv.swap_apply_self, Function.update_of_ne hj]
theorem one_gate_at (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (p : Fin (n + 1)) (b : Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x p (!x p)) ≠ f x)
    (hnc : ∃ x y : Fin (n + 1) → Bool,
      f (Function.update x p b) ≠ f (Function.update y p b))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ s' : ℕ, s' + 1 ≤ s ∧
      HasCircuitSize (n + 1) (fun x => f (Function.update x p b)) s' := by
  set σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap p (Fin.last n) with hσ
  have hg : HasCircuitSize (n + 1) (fun x => f (x ∘ σ)) s := relabel_size (⇑σ) f s h
  have hss : ∀ x : Fin (n + 1) → Bool, (x ∘ σ) ∘ σ = x := by
    intro x; funext j; simp [hσ, Equiv.swap_apply_self]
  have hsl : σ.symm (Fin.last n) = p := by
    rw [hσ, Equiv.symm_swap, Equiv.swap_apply_right]
  have hdep' : ∃ x : Fin (n + 1) → Bool,
      (fun x => f (x ∘ σ)) (Function.update x (Fin.last n) (!x (Fin.last n)))
        ≠ (fun x => f (x ∘ σ)) x := by
    obtain ⟨x0, hx0⟩ := hdep
    refine ⟨x0 ∘ σ, ?_⟩
    simp only
    rw [Function.update_comp_equiv, hsl, hss]
    have : (x0 ∘ ⇑σ) (Fin.last n) = x0 p := by simp [hσ, Equiv.swap_apply_right]
    rw [this]; exact hx0
  have hnc' : ∃ y y' : Fin n → Bool,
      (fun x => f (x ∘ σ)) (Fin.snoc y b) ≠ (fun x => f (x ∘ σ)) (Fin.snoc y' b) := by
    obtain ⟨x, y, hxy⟩ := hnc
    refine ⟨fun j => x (σ j.castSucc), fun j => y (σ j.castSucc), ?_⟩
    simp only
    rw [snoc_swap, snoc_swap]
    exact hxy
  obtain ⟨s', hs, h'⟩ := gate_elim_one n _ b s hdep' hnc' hg
  refine ⟨s', hs, ?_⟩
  have h'' := relabel_size (fun j : Fin n => σ j.castSucc) _ s' h'
  have e : (fun x : Fin (n + 1) → Bool =>
      (fun y : Fin n → Bool => (fun x => f (x ∘ σ)) (Fin.snoc y b))
        (x ∘ fun j : Fin n => σ j.castSucc))
      = fun x => f (Function.update x p b) := by
    funext x
    simp only
    exact congrArg f (snoc_swap n p x b)
  rw [e] at h''
  exact h''
theorem gate_elim_at (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (p : Fin (n + 1)) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x p (!x p)) ≠ f x)
    (hnc : ∀ b : Bool, ∃ x y : Fin (n + 1) → Bool,
      f (Function.update x p b) ≠ f (Function.update y p b))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ (b : Bool) (s' : ℕ), s' + 2 ≤ s ∧
      HasCircuitSize (n + 1) (fun x => f (Function.update x p b)) s' := by
  set σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap p (Fin.last n) with hσ
  have hg : HasCircuitSize (n + 1) (fun x => f (x ∘ σ)) s := relabel_size (⇑σ) f s h
  have hss : ∀ x : Fin (n + 1) → Bool, (x ∘ σ) ∘ σ = x := by
    intro x; funext j; simp [hσ, Equiv.swap_apply_self]
  have hsl : σ.symm (Fin.last n) = p := by
    rw [hσ, Equiv.symm_swap, Equiv.swap_apply_right]
  have hdep' : ∃ x : Fin (n + 1) → Bool,
      (fun x => f (x ∘ σ)) (Function.update x (Fin.last n) (!x (Fin.last n)))
        ≠ (fun x => f (x ∘ σ)) x := by
    obtain ⟨x0, hx0⟩ := hdep
    refine ⟨x0 ∘ σ, ?_⟩
    simp only
    rw [Function.update_comp_equiv, hsl, hss]
    have : (x0 ∘ ⇑σ) (Fin.last n) = x0 p := by simp [hσ, Equiv.swap_apply_right]
    rw [this]; exact hx0
  have hnc' : ∀ b : Bool, ∃ y y' : Fin n → Bool,
      (fun x => f (x ∘ σ)) (Fin.snoc y b) ≠ (fun x => f (x ∘ σ)) (Fin.snoc y' b) := by
    intro b
    obtain ⟨x, y, hxy⟩ := hnc b
    refine ⟨fun j => x (σ j.castSucc), fun j => y (σ j.castSucc), ?_⟩
    simp only
    rw [snoc_swap, snoc_swap]
    exact hxy
  obtain ⟨b, s', hs, h'⟩ := gate_elim_two n _ s hdep' hnc' hg
  refine ⟨b, s', hs, ?_⟩
  have h'' := relabel_size (fun j : Fin n => σ j.castSucc) _ s' h'
  have e : (fun x : Fin (n + 1) → Bool =>
      (fun y : Fin n → Bool => (fun x => f (x ∘ σ)) (Fin.snoc y b))
        (x ∘ fun j : Fin n => σ j.castSucc))
      = fun x => f (Function.update x p b) := by
    funext x
    simp only
    exact congrArg f (snoc_swap n p x b)
  rw [e] at h''
  exact h''
end Bow

open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

noncomputable section

/-! A variant of `PEqualNP.Library.LRAT.checkW` in which a hint carries no unit literal: when the hint
clause `D` leaves `P = D \ F` nonempty, the checker itself proposes the bit `fb P` and accepts only if
`P` is exactly that one bit (the soundness argument is the library's own, `stepUnit` folded in). -/

/-- One level of the binary search for the position of the one set bit of `P`. -/
def fbs (sh : Nat) (rest : Nat → Nat) (P : Nat) : Nat :=
  Bool.rec (Nat.add sh (rest (Nat.shiftRight P sh))) (rest P) (Nat.beq (Nat.shiftRight P sh) (nat_lit 0))

/-- A proposed position of the one set bit of `P` (exact for `P = 2 ^ u`, `u < 32768`; only checked,
never trusted). -/
def fb (P : Nat) : Nat :=
  fbs (nat_lit 16384) (fbs (nat_lit 8192) (fbs (nat_lit 4096) (fbs (nat_lit 2048) (fbs (nat_lit 1024)
    (fbs (nat_lit 512) (fbs (nat_lit 256) (fbs (nat_lit 128) (fbs (nat_lit 64) (fbs (nat_lit 32)
    (fbs (nat_lit 16) (fbs (nat_lit 8) (fbs (nat_lit 4) (fbs (nat_lit 2) (fbs (nat_lit 1)
    (fun _ => nat_lit 0))))))))))))))) P

/-- The unit step: `P` must be exactly `{u}`; then `u` is true and its negation joins `F`. -/
def stepU2 (k : Cont) (db : Trie) (id C F P u : Nat) : Bool :=
  Bool.rec false (k db id true C (setBit F (neg u)) 0) (Nat.beq P (Nat.shiftLeft (nat_lit 1) u))

/-- The hint clause left `P` (its literals not known false): empty means `C` is derived. -/
def stepP2 (k : Cont) (db : Trie) (id C F P : Nat) : Bool :=
  Bool.rec (stepU2 k db id C F P (fb P))
    (Bool.rec (k (db.set 64 (Nat.sub id (nat_lit 1)) (some C)) 0 false 0 0 0) true
      (Nat.beq C (nat_lit 0)))
    (Nat.beq P (nat_lit 0))

def stepHint2 (k : Cont) (db : Trie) (id C F x : Nat) : Bool :=
  Option.rec false (fun D => stepP2 k db id C F (Nat.xor D (Nat.land D F))) (db.get x)

def tokenStep2 (k : Cont) (x : Nat) : Cont := fun db id mode C F P =>
  Bool.rec (stepRead k db id C F P x) (stepHint2 k db id C F x) mode

def runWord2 (W M fuel w : Nat) (k : Cont) : Cont :=
  Nat.rec (motive := fun _ => Nat → Cont) (fun _ => k)
    (fun _ ih w =>
      Bool.rec (tokenStep2 (ih (Nat.shiftRight w W)) (Nat.land w M)) k (Nat.beq w (nat_lit 1)))
    fuel w

def runW2 (e : Cont) (W : Nat) (words : List Nat) : Cont :=
  List.rec (motive := fun _ => Cont) e
    (fun w _ k => runWord2 W (Nat.sub (Nat.shiftLeft (nat_lit 1) W) (nat_lit 1)) fuelW w k) words

def checkW2 (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat) : Bool :=
  runW2 stop W words (loadF F fk .nil) 0 false 0 0 0

end

theorem tokenStep2_good (a : Nat → Bool) {Q : Prop} {k : Cont} (hk : Good a Q k) (x : Nat) :
    Good a Q (tokenStep2 k x) := by
  intro db id mode C F P hdb hinv h
  cases mode with
  | false =>
    exact tokenStep_good a hk x db id false C F P hdb hinv h
  | true =>
    have hinv := hinv rfl
    change Option.rec false (fun D => stepP2 k db id C F (Nat.xor D (Nat.land D F))) (db.get x) = true at h
    cases hg : db.get x with
    | none => rw [hg] at h; exact absurd h (by simp)
    | some D =>
      rw [hg] at h
      have hD : MaskSat a D := Trie.All.get hdb hg
      change Bool.rec (stepU2 k db id C F (Nat.xor D (Nat.land D F)) (fb (Nat.xor D (Nat.land D F))))
          (Bool.rec (k (db.set 64 (Nat.sub id 1) (some C)) 0 false 0 0 0) true (Nat.beq C 0))
          (Nat.beq (Nat.xor D (Nat.land D F)) 0) = true at h
      cases hU : Nat.beq (Nat.xor D (Nat.land D F)) 0
      · rw [hU] at h
        change Bool.rec false (k db id true C (setBit F (neg (fb (Nat.xor D (Nat.land D F))))) 0)
          (Nat.beq (Nat.xor D (Nat.land D F)) (Nat.shiftLeft 1 (fb (Nat.xor D (Nat.land D F))))) = true at h
        cases hu : Nat.beq (Nat.xor D (Nat.land D F)) (Nat.shiftLeft 1 (fb (Nat.xor D (Nat.land D F))))
        · rw [hu] at h; exact absurd h (by simp)
        · rw [hu] at h
          refine hk db id true C _ 0 hdb (fun _ hC => ⟨?_, Or.inl rfl⟩) h
          obtain ⟨w, hw, hwv⟩ := witness_U a (hinv hC).1 hD
          rw [Nat.eq_of_beq_eq_true hu, bit_pow, decide_eq_true_eq] at hw
          subst hw
          intro l hl
          rw [bit_setBit, Bool.or_eq_true, decide_eq_true_eq] at hl
          rcases hl with hl | rfl
          · exact (hinv hC).1 l hl
          · rw [litVal_neg, hwv]; rfl
      · rw [hU] at h
        have hCsat : MaskSat a C := by
          apply Classical.byContradiction
          intro hn
          have hC : ∀ y, bit C y = true → litVal a y = false := by
            intro y hy
            cases hv : litVal a y
            · rfl
            · exact absurd ⟨y, hy, hv⟩ hn
          obtain ⟨w, hw, _⟩ := witness_U a (hinv hC).1 hD
          rw [Nat.eq_of_beq_eq_true hU, bit_zero] at hw
          exact absurd hw (by simp)
        cases hC0 : Nat.beq C 0
        · rw [hC0] at h
          exact hk _ _ false 0 0 0
            (Trie.All.set 64 _ hdb (fun c hc => by cases hc; exact hCsat)) (by simp) h
        · obtain ⟨w, hw, _⟩ := hCsat
          rw [Nat.eq_of_beq_eq_true hC0, bit_zero] at hw
          exact absurd hw (by simp)

theorem runWord2_good (a : Nat → Bool) {Q : Prop} (W M : Nat) {k : Cont} (hk : Good a Q k) :
    ∀ fuel w, Good a Q (runWord2 W M fuel w k)
  | 0, _ => hk
  | fuel + 1, w => by
    change Good a Q (Bool.rec (tokenStep2 (runWord2 W M fuel (Nat.shiftRight w W) k)
      (Nat.land w M)) k (Nat.beq w 1))
    cases Nat.beq w 1
    · exact tokenStep2_good a (runWord2_good a W M hk fuel _) _
    · exact hk

theorem runW2_good (a : Nat → Bool) {Q : Prop} {e : Cont} (he : Good a Q e) (W : Nat) :
    ∀ words : List Nat, Good a Q (runW2 e W words)
  | [] => he
  | w :: ws => runWord2_good a W (Nat.sub (Nat.shiftLeft 1 W) 1) (runW2_good a he W ws) fuelW w

theorem checkW2_sound (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat)
    (h : checkW2 F fk W words = true) : ¬ FormulaSat F := by
  rintro ⟨a, ha⟩
  exact runW2_good a (stop_good a False) W words _ _ false 0 0 0
    (loadF_all a F fk (t := .nil) trivial ha) (by simp) h

theorem hcs_congr {m t : ℕ} {f g : (Fin m → Bool) → Bool} (h : PEqualNP.MetaComplexity.HasCircuitSize m f t)
    (e : ∀ x, f x = g x) : PEqualNP.MetaComplexity.HasCircuitSize m g t := by
  rw [show f = g from funext e] at h
  exact h

def fn (x : Fin 6 → Bool) : Bool := (17215830674230536904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def fn_3 (x : Fin 4 → Bool) : Bool := (60072 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def rows_3 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
def F_3 : List (List ℕ) := enc2 4 5 (rowFun 4 fn_3) rows_3
def kw_3 : List Nat := [
0x18d666e351fea6e8a4000007f43b8001dd000965fc800000535a33f87ee604000000000000000000000000000000000000b98d239000000300770000004502992c1132251a0fed3600076d7fc675fcfd8b34668ca000de0594ae338dd97f68ae68002bc688fd5fa535000a180000009295876b430000000014c000374b297e684a157eabb5f8000dd227a694ce995310009543d000a614bced000000000000000000000017d0006e55d00000000297000000000000000004a5a094ba5a7f2960005724a0001645f74ac002845f47ec0052a000000000000000000000000052a9480044c8940000050617071d282f949c001b83f5498dbc64a4a00049885116239ccb98000890fc80000088c0000010849df9bf27e25ec001115048892a25350200292523a4548400520a3f479f800000000000000000a017c80000000000000000000000ec0009fc000008c6e5e31000000e5a8e800000000000000000000000024c884000004a5184fc000001471a051ba340028cd185f118000000000fbc002f77dd17e2f2f60011768bd160000019f80072a3adca05b8b858c00000000000002510006680bd1503ee4c4000000000110000000000005140000000000000000000000000001f687300012e89a7e00000000000000000000000000000000000000000000000000000008b60d59f01ea24228000000000000000067a001c905fa220a40010000000000000000001c89258b41c8002b8000adc00000000000000000000000000000000000000000000000008b21028802e00049000000000000000007200017a8548b00568785a0000010f8000000019e1107d8334000b1a1c0015b0000000017a0005e60ed9d8116742e10f21d8af158000005e435d9c8710006d800000000ad400000000fac13a7d0291543b0d6000000002b4001151c78466702dc918b68a63887510f2f40019bd0d12c7dd9b122a1942e8550900087229121156cd41d0000000001c8000000000050800000000000a0e000000000009f1598c47d430c7f8000000000000000000000506001414000000000028213b6681e5c70a58a22928180071a000ec8e9a04439998fe1360000000066476198b3065e35400000000000000000000000000000000000000000000000fd8a01a4000001982d4000005e313c9d07f65c14c491620e086c000005e0bbd280a365b4045500000000127d002921610d0310fc149c638b000001772ed49c665c500089c4e4000000009ec329980568659632b5d8114003897103f0468685d65850c21736a001f4cff5d47d926a165649e80021570e4e0612b15d2ca81980000000000000000fa0000000000027f2b00004dc7dc4d0000027e800000000000000000000000055e435741487ce1f1948007cc0013cb864984804d3e58993f27dbe465047df1cfa9f20000000000000000000000000000007c45827c3e136865c0000070b12d572141969e02f2ad0013dd259b35cf128afcf67c0000bcb842f04782505128e474004f5706b99c13df7026ca7a00089275c5119628c578ae816000f790993632a5153ba4a5ca002244f39e53c6784ef000e01939f54ec7d010800000000000009dc000003dd000510ae4ed88e0000000000000000446001115bf9358882253a800886df9562743ad3b0000009d6472750006fa00000000000000000000013a6740003aa329be0006f6de84cb261106c4003dc8851047d44064a001edaab07c10cbb8a100000273bda87e385920006f2de0bb1d43a60d27343e87addd91b22643396724e39c4f64001d23607cc4a80000000000000000dd8f92e44e6000000000000000000064056ce880063eaa90943c000f6270ce05c6000000000000000043b552dd5ba0005c4924e810c000f5cf8bd64e4001542111b84d00043a9be7c153cde35e3e4ad06c000dcdb94393df0e0ca02506c1046a09401a020090e00f600c0380c,
0x16ca000001a81d0d9000000000502ca800316429b18000004c8000006c4efcab2d71b6460b8c27000139341ec9440b015000000002ca000000002c9d92001284000001921206fad65aa00000000b2200000000b2163ec7426000d8448830120c5ac6a9800000031bbe39600037857000b50000004802bcc54255a60000000000000000000000002c658b000000438380c562ac4955848000222d23d708c2101db10a5c005872a819ca9a964ce2fa50000394724e43bd046072c329500127ce3931313088f55853d20021081b0322091f9c65a2426c236007a1e0842661b43661000093d27532b5f528c546c2d0000261af1a76281981fc1f00000000000000000000006272700049b20e6989858300160800000000000000000000016795200000060877527605de23e00000069580625268978f3afeeec0035d34a8f53200093200000000000000000000000020f35c0015f85989f1bc000001a46220005757d59cd6c4b8ad4148240035a2e06224c00083a278f4000118d64b7b100c22a64bacd000b30c39c592d5f24aa3c13a0016585604c321ac3ba7721b9dc23b17a5babdbb73464babd41c00098ca88e7474000c3292af268a0dc1a6ae1ac1b80000000000000000000005786ad5dc0000018031ddb0009295d80000000000000575000001dab55000ed05406a5235d1d9a9061e000e2419ae75c88b8bc764ec4000004c470e49800ae20000000000000000000000002b856f000000830d1472001d82383ced5082baf61d060368d061ad4c004174106860b0006a48dd3098522c680cf96d0c01756549200105586236616001d726027e0009f0c60ea4b60a41375a23d6496c384002b730a8241f6b6c91000eb0002c80000009ea357560011a56c001044a800000000000000000000000007547040000040ed46480000000000000000000000000000000001e6ad60008219e91e0024735061200246c8c000001d4ac7820b180056a750000000000000000000000000000000000000003080000009625f916000000f251f03eb4d6869f59cc23a758a7940000069ce9800566aca31519a06ac8d3502c8a2570396223200000206ba50000000019d19e3c6448001760020628e00004c81c0b00000000000814002b19e4000d300048800000000000000000005621e0000f18000000000000000000243800001024000000000000000000000000000000d2eb0c0890d214000000000000000000000000560000000000000000000000000000000231abea34000000000000000000000000000abc7880028c00157400000000000000000008c2ae4840000000000000156c00000000000000000000000000000000000000000000003a4ab4d28004830000000000000000000000ab27840030700120800000000002ac0000005aeabba300120400000000002ab000000002aa8ac000c18003a2001552a9d5200000000183aa2b0c00000000000000000015400000029f20117800742002a78000000000054e0005a9d01e080f01aa68000011fe3f47d8f8000e01158f6e7c00405a9952ea55490005a41147a102001170000000009e0000011e400000000000000000000000009c408a2ea425e0011e202305608000005470015180000000000000000000155019bf000a2aa2c03000e78000006921340010200077c00477000000001828ecc0c002c2000e76a200000000000000000000000000000000000000011ea194e00097400000a84000000003bc0c9608ba8ea809810005800000012a402a2400348a835023a000000000808184b81d20122d37ca229fc730005a200abf000e72390000011c400000050670432874590029f53da783980003c2ce3bcdeb9b7fe8ad1525b4b4001ff2be8e0d1dfec6f7f8fec00200098c0453c6ea771b48a0000000000000000000000000000396361ffa74af580539a700000000000000000000000000000b2,
0x66ebd57a93726d80000000000000000000003717a6000000000000000000000000000000000000000000000000000000000000000000000ba9743266b8000000000000000000000000000000000000000017cc00000000000000000000000000000000000000000000000000009c55331e0000000000000000000000000002f9000000000004dabe200000000000000000000000000000000000000000000000002a56e000000000000000000000000026ccd80000000000000000000000000000000000000000000000000000000000000000007a40000000000000000000000002f84d79ad3566a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d19a6dbe1b80000000000000000000005ef9a4000000000000000000000000000000000000000000000021b1924900000000000000000000bdc002f6c35000000000000000000000000000000000000000000005c246c00000000000000000017b2f5cd19a17a8000000000000000000000000000000000000000003e000000000000000000017a40031d5c0dba1a0000017a2f380000179af2800bc8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e836d00000000000000000000000000000000000000000000000000000006d90cc00000000000000000000000000000000000000000000000000000018e00000000000000000002f1c3299f33af100099b332f0800996000002df994f3ef00f748ef38a195979a000001ee79977e64bcb794b78005de39f0c6644c798d3140036b5489c12326f42000000430636a8ce7000000000000d3bba644321ad000000000000000000000000083e17cc4bb976e61dda985766ec5d700000000000001758000000000000000000000000000bab752e9800ba5744005d000000000000000000000000010b9e4cc1b9f73ae6dcc41cb75512a1540a7e604bf97d2f65e5cbb95726e45c7b8d7165ddc4b860000000000000000000974a7a5ccb896f2d8c83c878ef19e29ac6d49b98d24553aa7106bc45b8000000000000000024496b2d259cb29630b6584af31eb6d21a6d5b42d000000000000004ae95b7094d95839a5ccab9cc0a1705e1dc01ed6fc105be0480bc99a6c1402fc16a6b5343d42780e4196f5b48020216f2dddba000002dcdb8b6f6d800000b6a068028040010b2da00a002024005b316003c0300b5b200041db20016c400000000000005b000000000000000002d780000000000000b5c0000000000000000000b5a00000000000002d600000000000000000002d5800000000000000016a8000000000000000000000000000000002d480000000000000000002d40000000000000000169c00000000000005a6b4a00000000001692d1da200000000000b4368000000000002cfcacb3d676ce59bb34da000000b320000000035650a158000005c800000000908d5000000002cc000000002558000010a800000954f09e08000000000000000000000000b2e000004a90000018ca0b6ce000004290000018c000000001352690012a00000048246a538000000000000000000000000000000004a6000001e018eb2c000004a50000016c0000000014c98d0010a0000003da4658b800000d9800000352000000001e842c004a4000000c614194600000000]
noncomputable def kk_3 : List Nat := unpack 11 kw_3
def pw_3 : List Nat := [
0x154600732232132016b4b00064b82210350080003090094b100091440541d2c82c42c22c04b914300735531a2a21cd00018641d1842c42c22c003f4b80352212532522805463090002ca40503930900c14427606d0451090df4b720f39926e3444ab5990001be0751bc6c80e022b1ba4b700c24b27723d1a305e05326818c20f39926e3445a35a00001be0751bc6c822b1ba0db4b70021060600e40580634b50030010001f291440a41d22836c4413364520744b60244b929d4b84b74b64b501900094a0741bd4b50df3c110a13f04a0101225995a659e4ab00040440a41d22948e0401250eb48a48e15600b0121cb15a37443800e0821020003ce3da3e200414948a00b3a50121f037101140d0db1334b30050821020003ce14c3d03d23d63da3e23eb3d54b40401250eb48a48e00b3a415615a3741ef0114b20c421000500e52008200000614c3d03d23da3e23eb3d55194b300b14f0ba09406b0000063d03eb0081474b20354b44b34b24b10090009142c81854b10351104b44b34b24b143c00756d3763223213200000090af2c80000394045495522430073ac37632232132041100000f00d0002c903940554642d0931bc08c1b421621716054d0001f05b56f90aa40452d1df1ed3370d339f38e17913f59a4374ab0002280e12202222242264705230073763223213204112431223ce13f0df17101e00000f00d2414ab5995a80002c903974a4202295221710ef01e02906a03907914f00b0ba02a00a00d5a84370000a52290dd5b60392c900851552e1f15210c404f13301129a1721cb0050008de3d528b5200405235225215200002926745054fc57458152d54650558f58e0003390750a51bd0392c955f1f14874fc01709d0221780ab0100f310a43759e0003390750a51bd2290db54e54e5de0d50d347f3ea36459a43759c0000e122a22821e2202222244724f144812c23b08319b21823e1c50000751f13391bd0392c90a554b4734f019342d4c05ce5cd5cc5cb54f3680000aa3361f542d1424b900094a03f3011bd4ef0074f14f04ef4ee0001861845664ee0244b84b74b64b50632bd34601900036c22894a9141f24223363ec6e155111b0073b131a2a21cd00626230909533008c0005b55c55d203c1866ab68c1842c02c22c41f354b11b0073b131a2a21cd00630922103553353253126253009533024f24d19708c09354a0be02c00d20b00800000954922a22925a2591602172161b454d0000aa5b56f95b75b95bd5c55d28df54a0f900730c2a21cd00630942c25300800000091418440540d03a2c02c22c55330e00072c91cd0063094af2da25200800000091418440540903a2c02c353225f0330060073094ae2422d928000800000091418440540703a2c15310355335325315300002ca2c86aa53019342d3c825925a22922a54f3680000aa6f93341f554a42d1930930be02c26b09f00f36854f54d0000aa1e81ea1ec1ee32c32e3303329155490931602172161b40d907a3be54802c09f00f13200154d3c20004710aa48e94b54819354b54a54954802e26b0be00f00154f00094b71654843742e4c35db5da4c25d94c15dc59b5833680003704375b736800033b54f5b63680001f754d5b53680000a93c20d30e13ca3c92dd13f0df2400f355a55243755154f54d5bd0235be01f00f5bf0f50015c03c236859a4ab5995a259e59b0009813680d30e93c92dd13f0df1ec0f35d45555513c20f501f02300f00136854d54f59a4ab59959f59e5830009813675510d310e2dd13f0df29818b5d35d155754f3c20f501f02300f00136854d59a4ab5995a059d58300098136554f13f1790df0d32411a75d25d05cf48654d3c20f501f02300f0013684ab59959a5a859c58300098136354d5b05940004c45945af5940004c25a85ae5940004c05a75ad5940004bf5a65ac5940004bc5a55ab5940004bb5a45aa5940004b85a35a95940004b75a25a85940004b35a15a75940004b05a05a65940004af59f5a45940004ac59e5a15940004ab59d59f5940004a959c4ab5940004a74ab5bb58300037359b5ba58300022f59a5b95830000df5995b15830007aa59459a59910259b0822c859c00f0af3b759d0015b35834ab3685b45945bc5b859e5a05a25a35a50009b7583,
0x119c40913306b1ee0003d13cf0063d41474ae0354b042c4af4ae00900091403e2c818342c0071430f91760a00c61a019e0000af18400040a40c41c18403b4f600718e42c4b91760a039819e19f00654659b4b14f61f541f0a11b21bf00c2d63dd3092b224f19709552d09356d0000090af1842451652eb32a32b1c51b43b816601523b19b23e54d00007536c47347547a48c48e0aa2281be33933640a6ca4230a55b56f95bd5cd5861b81b41f041f0071d34401760a013d41619e00659b4f41261f90000af18400007536c47347547a48c0aa22833640a6ca42340740d0383d63d03ed2c94f612d4472430009144233ed2c91854f409321909533216138b38a5a91551ca1ea1c754d00007547647a48248c48e1f41be33940a1b64230a74f00060e659b4ee2624b15303990000090af18400007536c47147347547647947a48148548948c48e0aa22833933640a6ca42239900c1f503205d04941f2cf3101e71bf1681dd1003be2672d11c807a4f64f04f41b90e630900659b1504ee3990045480000090af1842451653c200007536c47147347547647947a48148548948c48e0aa22833933640a6ca4222c939900c01507b2af13623b2ce3e931219b20252d2032d426523e3150d92d50000754714734854890aa1be3391b64041bc0a54f600711b0f94924154fb0332831b757e4f032e32c47552d2d22664240d907a1c803b10006d1e74f62123830003090090af1843c20000754714734764794810aa33940a2c918403917e1bd4f04f400c30a01507b2af22313649623b2ce3e938931240019b20252d2032d442126523e3151e90d92d507a5a909216c1760e03090090af1843c200007547147347547647a48548948c0aa1be33940a1b62c903917f4f400c03205d11d3830492cf3101e71681dd1002672d11c800007547647a48c1be33940a1b63d40a75a907a1ea1e913924d1e62c90870e00075860631da35251803d0422601420000af1843c200007536c47347547a48c0aa22833640a6ca18403f59b07a1eb1c512019729125f0200333c200047348c0aa03f1f317d58600743f32404203d00018618454f55151800c26f2a326e20f3fc2563443992bd0580634642aa2601422430af18424516500d00007536c47647947a48548c0aa2281be33933640a6ca4222c918539907a4222d11391dd1e63103792131831f751712a00b55a51800c3d036e4361da35244146424516500a00e3cc1425203c200007547647947a48548c0aa1be3399146ca8de18503f3d51f34640400eb27e33f10334d00029228a3d63e200555a07a3603153332023b42ce44410c3c20000754850aa33918503f1f31bb3e351804051851700029228a28c65d51700b3a540d1f02100000060083d53d614b52504027f2f820600b3a61561cf00a00e0008de00828a3d93e614946500c03205d0492cf3101e71681dd1002672d11c807a26624f30c2a33db4662451651423c200007547647947a48c0aa1be3396ca18503f1f33d746430c3db24358f08d52546341a1d91b90921b725458e24f5862002091b22fd1f50c111d2a300c05041f2cf1e71bf0951681201d81003be1552671eb1ca1c807a57406336a55a26f26e20f3f54654640af1843c200007536c47647948248948c48e0aa2281be33933640a6cb3f500731a42f2a21cd0060e64ee0000af00003c4226ab2c003a2c22c62c418458f0070201d503d04229130e2600060e64ee2624b15300000090af18400040a4164204222c858e0071d514315b30e3551cd0065462624b15300003090090af18400040a41642241d4054072c85812fd1b22a300c0fa2093122002032952d520f46426e46526f3f50000754794891be3396cb1bc0a557407a2951c82001002091e71b211d2fd2562a355a2fe05826f3f53c20000754764790aa1be33940a6cb30155a42d3c83680000aa1f556d07a2951c82001002091e715e05000c4f620f39926e3443c20000751be40a6c81ba4764790aa1b840d33955a07a2951c82001002091e74f63833c200007540a4764790aa40d3391bd4f60d321f21e0b721d21c1a918c10a59a5a85a059e0002283d422a22c0db5570df1411090ea0454c95995944ab00007543b45822b55519f53139700091440a4054071842c1,
0x15a359e4375945a70000750db4704722294058de4884780023d13cf46411712107a0930771602172161b456d3c254d00048f4703ec0aa1f25b545f0931481602172161b40bd1080f63cd54d00007547747040b0090ab45c0930440d40a91380180ae06613007a41f06740a3dd56d0ab0f354d3c243759e0000750db4704722294054783cf1ba3d44804740aa40a09303806f07d05102901c01b0ab0f31e02980ef24154d4375a85a059e0000db1f41f21f00a541f01b03007a0930771602172161b456d3c254d0004774703d40aa1f25b540a00c1442762492e406d03b54e10707a0771930fb20d2dc2a12a029f29e00400101f3c254f3680000750db4702294051ba0aa1f33dd45f4e300014e14653038940a00b00a0008de0023cf0083834ee15024300658130900900000851233a3ce51045439312201f0d33153120e10e910e17936742942836536413f59a5945a65a359e59c4ab00007522a0e131200b4af00e3aa40a50d0d55df02339245213f36442742a5a859f59c4ab0000e12273154b952652f52e3ae41a00612d4ee4b14641f645c1394221dd3102131831201f74a15171682c712a2cf00b11d0c10ba1e74b204f3d806b1003895053bc00e00a1481352e50a11b215804e30938300c57401500900000807b2b224f24d19720d1360fa4963dd3b823b2095492ce09331240052d16619b20053f2025431b432b32a2eb2033043032d42d226642126523e2953154241e90d91c52d507a41f32c19000456d5483cb2de33e2503ec45a33c39045838f33b2f32f13ea38e42e4c313f3644a33654274a44a54a74284a842942a36736854d3c25835945a85a65a45a35a25a15a059f59e59d59c4ab00007522a0e122d3120071b01f42751f330d4190064b822217a1b64f41f81261f900800000091441d0383d63d03d23ed42040e4232c946446400654b26222217a1b61b92811f81261f945c09500800030900900007547647947a48548c0aa1be3395b55c54051f391440740940d41d6ca8de3d63d03d23ce3d53ed5d245c4b95335325312624b153000900040591440740940d41d4222c845c38314820d09333216138b38a1ca1ea1c756d32c36854d00007536c47147347547647947a48148248548948c48e0aa2283390a741f48a01155a52552011d1e71003bc14813510c15f1b238300c01507b20d1360fa3dd3b823b41d2092ce09331252d16619b5422002021b432b32a2eb20326523e5892953150d91c52d556d00454832c00a0053992d836854d00007536c47147347547647947a47d48148248548948c48e0aa2283390081462920a53894af32c2182661c507a1553352c745f45c39900b38941f50500e00500a02c3c200047147347547647947a48148c48e0aa1f132c0114e24e100014e14c14653045f07a1550d93352ea2c74093d81ee50500e02c3c200047148e0aa1f100314745c07a1eb1c533421823419c09406b3893c200047347547647947a48148c0aa1f10093892322192101c701107a3d63d52661e432c38900502c3c200047547647947a4810aa1f100914638928e32d1cf1ea01107a4391e923138945c1f02c400502c3c200047547647a4810aa1f10091463d73892191c723207a2a72d201132e1ef4b02c300502c1f02c43c20004764810aa1f10091463d73d345c4b00d240a43832e32c3892ea2d22661e90d907a1553353ab00550500e02c3c200047147547948148e0aa1f100541f40a41f3994380008de0053cf00840a34c52045f0008de00528b4383f540a1cc5150050008de0053cf14c28d40a04045c51640a3f54fb00500e3990008de0053cf00828a28c41f0114381ee00014e14c14a5133f50404ad4ac5c129a00e0008de00814d3990404ad4ac0114fb2f745f0db34c20400b4b04af4ae2193bc1001e738300c0a100e00500a32e32c3892ea21802c41f01507b13623b2092ce31219b2002022032d42d226626523e2953151e90d91c52d507a4f03992451653f556d0045483c200007536c47147347547647947a48148248548948c48e0aa22833933640a38345c04040a15737100e0008de3cf00800528a28c14b4fb0113d71f01ef40f2c42c30003d33d73df14e1460094b004045e51b51a51940b5650003d13d72920034af00b204,
0x159c1bb4af42d0f63c83680000751f542d19034b1145550d806d2e91942c738315804e4aa56d0bd0da01b0ab0f31e31aa00101f43759459e0000db2290750a54aa00c24c2150d80ea1904ad17814611c09d4ac4aa14101010a00400101f56d0bd01b0ab0f343759e5940000db2290750a51ba4aa00c24b27723d1a328b3062982695a35a00000db1be0751ba1b21b41bc36f4ad19030503a10a0f359e0000db94a1f43384404ac00c24c2152b12790d811454e00400101f0da1e31aa4375940000db2290750a51ba3394aa00c13724c2152b12790d70d802111454e02b0da07a0661932ee20d2dc2a12a029f29e0ef2411e31aa00400101f16a3160cc3c254f36843759f5945a80000db0aa22907540d3eb1f349607a03701b0680303c20004770aa47c3db3d41f147839648c0402112511f701156824800014e29214c00528a1463e13d951c4640932ea08c1602172161b41080f654d0000754043ce4700ab45c07a13001c1980523c200047b3d33d84740aa1f145400708702003d0420cf03605c00018618440b40f4210393ab00b2c73ab00a38900550500e0000088de3ec2c737608e38324320b00000091440400818545200b2c73ab5053894f400e00500a4b120b43c40a01300900000832205a01401012201f0d33dd14118c10a0df1090e10e910e17920e31259a5945a059e5994ab43758300007522a5eb44738328100d03522125325217a16b0c500612d3204ee30900040542303c1862ca40600818443c03500d22125325200516b40a32024303317a0740c50063d800800030900900091440540b40f42340600940a4b124300091403e18524300708703d04210411505b0840f10c410b1330111ae0f81590ce08303522125325216b32017a00040540b40f1862ca00903b68e17c14e18440a38907c0053831620234520005eb6092273dd03522125325228016b00612d3204ee4b132230900900000805a45412201f14116936214e36343759c4ab5940000755eb0db5ed22932200b2c73ab4474ee12d00616b37628138332238950500e00500a00d05a14100800030900901f5940000750db4704722294054072c932232043c0001863ce54937640a22f16a1824a63164a20710cc07026120730b2831b72232c51e40c42312e22711332a60114093223dd28116b3763202430063d845c1580ab0f301e1a901010a02826805a14100800030900901f00500d4375a259f59d5945a359e5a80000750db4704722294054072c90093220070202731d51a11c307912713c34f1d131e0004214171862c900903b18418214d4093c004a34a0c632215b23000736602001d0871a10a710407912805b13c1e50f12320ce1af31f2482100f801e1a901418c45c01010a0ab0f328116b3202430063d800005a14100830900901f5a64375a459459e5a05a80000750db4704722294052c900918214b32246434a16a3c031604a0cc0bf20717c1b71c01e40ce2e33d51592c707c38900550500e00d28116b3202430063d800005a14100830900901f4375a659f5940000750db4704722294052c90091493dd4ee12d3cc00042318600903f3d83893d800014e5303893f53714093833990050008de3cf0083830931482191602172161b40bd1080f632234a2303c036604a01d0841260c606911513d14313403d1750ab0f301010a28116b32000612d4ee00005a14100830900901f54d4375a65a459459e0000750db4704722294054072c918418337601702209d07a1770771933dd0fb20d2dc2a12a029f29e3213220ab0f33c254f36843759e0000750db4704722294053cf3d13d54844880aa32200c2493e727824b3e406d41e23d03b47804c54e19310d0ee05659206e10707a01806702a4bf4be4bd4bc4bb1e12694084aa00400101f54f3c23684375a75a30000750db4704722294053cf3d10aa1f13220930a30440c20fe02f01804707a41f56d54d3c20000db4724844880aa1f21f032100737632232132000018618454932000c2493e73e524b3e406d41e23d03b47804c1935930624ba50609a0934774030e50440c20a939a0ee0c801a01804706603c07a41f06745f3dd56d45c07c38906b19c1583830ab0f31e12694084aa1e31aa01010a02826800400101f00554f36854d3c2,
0x13120071340f91760a00691a019e0064c501237124308e0053760b70230b513a2ee0fb0d308f1521070102302b616a2b52b42b31690451a83181191ec1181400e718a1090df20e0000090af1840f30ab01b05759a43759e5a45a259f59d59c4ab59958300040a0a56f943b1f370170d0e03723f537237100014e5133710351630e217b11606c0e807e05601c0791d91e11e006a3172d70aa0ff0590293a81830ef4611f717151707f12a4b400b3990750e71b514012318d1020b510955a08920a5200b011800e0234375a35a05a859f5a44ab5a159d59c0002ca0a51f30dd2273d50390084c501b0ab07a1a81ce0570104e33ab01e4c403c05412916702703103b1901df0531512082cc09c06d1a32ae24a3821d621238442d16918a0b61090130e70701400cc11801d20a00000106c0870982432370cf01401f4373c259e5a459f59d59c4ab0000753365f50dd2290391bd4c40123993724b40680781980670a20390930d40a91380aa03808f18906115218810702907a4e147408408305b00d03512c0b303300704208d05c05f45c1682cf3860ef51417142d18218b16a1ec3a33bf22f24023031800000917b0e224301f02709c1d60130e71672cc38207014012920824a0cc11804635b3e102d18d1813ba4fa0711190541512ae01d20a25925a22922a03c03b06d2120b610916918a54d3c24375a84ab5a45a25a159f59d59c0000753360dd22903969717e18203e1bd3397026064c40933344c74c64c54c41ce17007a4fb4f045c0ab1a801042d18218b0b610925925a22922a03c16918a54d3c243759e4ab59d0000753360dd2296f96fb6fd70170570d48d71540a45c09313806703805707d05118810702901b16918a18218b54d43759d4ab0001f40dd6f96fd48d40a4773cf0a54fb09313803903805707d05118802901b07a4e122d54d3c20001f43364746fd32c32e3303320a648d71540a4773ea4f00123993724b406807819802a0a203903009313803805707d05108f06115218808102901b07a08245c10242d16918a14e1a718218b16a1ec3a33bf23031854d3c24375a45a159f59d59c4ab0000750dd4046fb6fd70170570d0a648d40a4773ce45c0123993724b407819806702a03009304409a07d05108f18808110705601b07a1e14e131754007900d0281491b70350bb23841518e2731d40f90ab0071a81d902001006a0363ab00000924314e1a718218b23031825925a22922a03c16918a0cc11802d18d17b0e206c0870980cf54d3c24375a359e5a159f4ab5a459d59c0001f43361f203991403e0dd6f922940f6fb6fd70170d4214e33ab01e0140104e21a918c10a0002431422995a85a059e0000753360391ba1be1bd22a0db4e255a0890b036631623016a0901530541291512082ae24a3b23512743240071751d31d24121d609c02701a14e36300b07514f4b209446440d07a0da1140d83993e807c0e63894e14c300e0053fe1025200ff05916202307f0b55570d342d4ee24314200044720e31226814121c21d10a21e18c21f1a91e31aa25925a22922a03b4ad42b06d2123090092995a459f43759c3c259a5945a85a059e5a35830000753360391ba1be1bd22a0db2284e21cf0114640003d93e128a00614e29200814c14a14646456300b51740d1cc21052000e0003d58de00600814b40d00b4643a60003d93e128a00614e29200814c14651c4640934304c74c64c54c41ce54d0001f432c32e3303323343360ab4e100c3e824c2152b12790001be4231ba59c3e81b95300002ca3ed6aa4c30d302301f00f21c21d10a21e18c21f1a959a5a85a059e00022a22c0db9154b90d302301f00f0f500121c21d21e18c21f1a920e36510a59a43758359e5a85a00000db94b4b836216904510806d08c21230920d0061931502dc2a12a029f29e4ee0932430090000083d43d34db3e84da4dc14229900c4af24c2150d80ea4ad14611c09d4ac00414142d4ab43736854f54d5940000db07533894a4ad0e61b90061621500d34ee58e05a2430000083e52141783e81422994ad4af0d80d723d34b1e228b1902692411411aa21c21d21e18c21f1a920e36510a00411c14609d4ac42d59a43758359e5a85a05945a30000db07533894a22a4ad2c72e915804e000075,
0x13381f24510931731ad44e05209106f01c1e02d70530f554d4375a000022b0a50dd1bb3d83381f24444fb0931741731924510390aa0380290ef1714c701609704b06a0790c14b411d4d10351b83b505c18e2da24215b0420a12e51b215f09e10c07603420a0090e41060723c13990064f745201237100514c0b80b203f18d04800808e37600000f04e1350dc02418f00c11e23c0150254b51b11c415e18700406d16d14b0550260e716516f10f1181801a41241192851860d61400190f50bc04510954d4375a84ab59d5a259f59c5a15a65a400022b0a50dd0711814fa0931921ad4ff03007d05101b0ab1a84ed03a08b4d117705802418f00c11e23c0150254b51b11c415e18700406d16d04510914b0550260e716516f10f1181801a41241192851860d61400190f554d43759e59d5a259f59c4ab00022b0a50dd07140a5844d100703311b1d40c90741c20d000018640641041418403b4f70ab1a802203a01743759e00022b0a50dd3394404ed03526c2d908408a08d4c905f00900f0008de00818403e3d403940b4e31a803a0ab08b01b05805759e43700022b0a50dd0713015841f340a4d10073f503d04208408a08d05c05f00000f0008de0081843d403917e40b4c902418016528517d04b1131a416f1860bc0970024c600300401903e00094a40443a43e44244a45742059a3cf4c60ef17102b0160214375a80000a53390dd22b4564c738315804e00c2121442762492e406d0001be40443a3cf0754c600c1942121442762492e406d0450d341e3e401237100508210220e3120040011092b30e72b41402b51182b611930900909f4c559a5a259f59d59c4ab4375830000750a51f30dd0393ce3e40ef0295220aa0363f502000703d04208a08d05c05f40800024308e55230900909f4370000a51f30dd0398de00817e22941e0ab1a801b01005743759e0000a51f30dd22940a4084d142c0070202730360bb01e0281713170ef1e102b06e34502104c1800d723d26f2b024b00024308e5523090090711195a85a34375a20000750a59143390dd03917e2291bc1b93e700c1942122493e724b3e406d41e23d04551305e0d30145973172d74081e11e059105601c5070e807e5770bb0cf4ed1d508720e3120040011092b30e72b41402b51182b611930900909f4c559a5a75a35a04375a259f59d59c4ab5830000750a51f30dd0393ce17f3e403526c2d90073f503d04208408a08d05c05f05701b0ab1a80b74c50123710050230b500010924308e55230900909f43759e4ab0000a51f30dd0392274c50405e004f4ce4cc01103531b4320b324308e55230900900500e3990009140398de0082c42c62c817d3f500703311b1d40c90741c20d000608e4520641d70fc0fb08118906110702718104603b09c3ba35b06d1953274f719400c2ac1a30310411e02d72142b02e83290590d71830aa0211f702902b5170ef12a17100b07f55a4b45200b71a80ab2ce00e00837600000400100f39901237100508210216918a14e1a73a33bf22f2400750e71b51400b011812318d2b711908920a4375a05a859e5a45a25a159f59d59c4ab0000753ce0a51f33390dd2270382ce00c19414427606d03b1070fb2ce17814611c09d05701701b02200400100f08210216918a4374ab0000753ce0a51f33390dd2270384772ce03543418e0071fa0e022203317a26123530b0740c51d72ec0644351891880811bb18116702717e3ba2cc09c2453e238015d00c2e64492081292ce00608e45200800901237100537600000400100f08210214e1a718218b22f2400b011811c14617809d01702205701b59f4375a259d59c0000753ce0a51f33390dd2270384774042ce4d142c0070e00332350742ec0641880811bb1670271ba2cc09c26f3de14500c2e71510542ce0f91a015e2ee20915220000000400114e1a718218b16a1ec0750e708920a11c14617809d01702205701b5a459c43759f59d0000759140a51f33390dd22747718403e03b7012ce06408107402703309c00719513408800c06914713a2ce08f20200000400114e1a723031811c14617809d01702205701b15e2092000f91a02ee15216a1ec43759f5a459c0000759140a51f33390dd3d047718403b70170d2ce3124c90000750e1,
0x102008408a08d06a0360c405f01e0db0101710111a80ef3d71f00ab06b17040f2c40bd19c00608e21b3f62fd24e3424f73201a635c35916e2ca36e1912e03294f94f514615c00c3f32e42763833410241642842fc2ba2fb23a0021a22490030040194b50f613200500800000900f0130e702d18d07111927a1e814e1a72ef29616a1ec3312d322f2405a859e4375a259f59c5a10000ab1f543b8de2294040dd1ba27618e0070351d902008705b0e217b06a0360f10cf06c01e2480141710112d70ef3d71e01ef06b17040f1542c319c00608e21b3f62f03f33424f73201a635c2cd2cb2ca4354d22e83e227738015d4b50f613200500800000900f0130e702d18d07111927a1e814e1a72ed29418218b3312d322f2405a85a04375a259d59c5a10000ab1f58de2294040dd0713002ff0091b73f300742c0202731d51270360bb11634f01e02831e1713170110ef1e11f01ef06b1702972c42c319c00608e21b38c2fd3f33424f73201a63113592cb2ca3d02b024b4493de1454b50f613200500800000f0130e702d18d07111927a1e814e1a72ed29418218b2ef29616a1ec5a85a343759f59d59c5a25a10000ab1f58de2294040dd0713002ff0091b92e421b17035d0ef30017123401e0940364b002000608e3f62fd3f30074f732035c3592cb11a2470f74364f83df4f34b50f613200500800000f0130e702d18d0711192ed29418218b2ef29616a1ec3312d322f2404375a85a259f59d5a159c0000ab1f58de2294040dd0713002ff0091b327600c1442762492e40001be1bc1ba57f24900c1442762492e41a20022643e850633621b38c2f01311702971541e305a0ef01e1e10281e00141aa1412411a926926829818c0030044b50f61324375945a85a35a00000ab1f543b8de2290db5064051223cb5233150df50738e1090e10e910e39f3871085055994ab4370000ab4701f58de5eb50700c1442762492e41a20022643e850633601402805a01e21b38c2f01310d31702971541e33dd0ef1e11e01aa1412411a926926829818c0030044b50f613217910e0e90e159a4375945a85a35a00000ab1f543b22a8de5eb22c0db5070110942a92e11cf23430828e3831372782ad19431349935a1a200235d2273f91ff02418f3c73c63c53c400301900500043b94a0748de44444c45642141740f1bb5064ff02c0000ab5b51f14ff0bd24e0ab03a0f310a0df1091ed0451df38739f10843759e5994ab0000ab47022b1f55053832ea3cd0000ab5b58de1f14ff20d10819308c2dc2a12a029f29e36854f0004044703381f34fb19320d2a12a029f29e0931741731921ad12150c1314041141170da54f36854d00094a1bb3ec45848f0a54fa38319415806d04e00043a1bb0754d14d14e311d4510064f708e4523760120dc14c0b804800000837102400f00513518f04e00c4b518011e15e1b101506d16528514b1a423c1871c402516d0b216f1860550bc0040190f50451090260e70d614010f11803f18d1241195a25a159f59d59c4ab00022b0a50dd07145103514a22529023826c0880c900742c0791d902006a03604b0974c74510c14b40a12e51b215f09e10c0760090b10c003420a3990064f745201237100514c0b80b203f18d04800808e37600000f04e1350dc02418f00c11e23c0150254b51b11c415e18700406d16d14b0550260e716516f10f1181801a41241192851860d61400190f50bc0451094fa4ab59d5a259f59c5a15a400022b0a50dd0713d545120d4a01932b22dc2a12a029f29e45134a4a90e402418f00c11e23c0150254b51b11c415e18700406d16d04510914b0550260e716516f10f1181801a41241192851860d61400190f51060723c136854f5a659d5a259f59c4ab43700022b0a50dd0713d53384510931741731924510390380290ef17101609704b0360200070980870cf0a50ad4fb0064f745214c0b80b204800808e37600000f0dc02418f14b05516516f1801a42851860190bc4fa0c14b43992e515f09e03f18d0a12131831f751712a00b55a52010c07603420a1b200e01237100513500a04e00c11e23c1241190150250260e74b506d16d0451091b11c40d614015e18710f1180040f554d4375a859f59d4ab59c5a25a45a100022b0a50dd0713d5,
0x133624e1310bd4531e321f21e0ab21d21c3621aa1a926818c0f310a0194b538c3e83870f600413221b3b73882d018a16943759c59a4ab5945a85a35a059e0000ab4711f54230db24e0351630e21c310426c1d508700738e03317a0740c500000924342c00091440b40f41703e03b2c840639f08a03511518e2da04200900091440b03e03b2c82c018138e02446f3fc46e3fb3fa35e0022643361311e31621aa1410df3150f60191324375945990000ab0dc1f507230059d22738c02418f3c73c63c53c401900094a0743001bb3874f44b10009143ed4231852ef06305a4870001f23361bc30091460974d4222e435c1a616e0022ef3592ed27a1e814e36300b07514f4b209446440d39907c38900e00510252016207f0ff0590230b55572fd2e403a33621b38c2f024e1311702971540bd1e30ef1e11e00ab1aa1412411a926926829818c0f310a0df45313f2cb26a18a1693b73882d00044b50f613243759c5945a85a35a059e5994ab0000ab4711f530121b55a0890b036631623016a4252965032ef3bb41c3283df00c14515d15c3b90044b50f613200e0235a459f4370000ab1f50db22728a00543d1ba06f2ef25f37824358f1d93f23f13f025408358e1ff3f91bb25531349930f3570022641372781772e90082624c300926a00007407230144044c4564583d53e13eb3ed3d143d4221bb3592e93e835e00249c3fd0000740721be3014583ed4232ed0110941cf2a721023428e2322c70051372ad1772e904e35c35e31335a30f0023583fd1ff2271bb05a01e0140100000740721be1bc3015f15f56076094404444564582292e41504ee0062433093933ce1220d32de3153670df3623370e10e910e17918a00800000959a5945994ab0000ab72f43a9145eb2cb24e3580bd1bb0ab0100f310a0df3cb0d338e1090e10e910e1792ca4051640242842fc2ba2fb23a0021a22490230f404e2764b50190040035050f61323870934ff1602172161b410839f43759e59959a4ab54d0001f20ab4702762fd0b613f4ab00022a2264055ea2ca35c1a616e21b24e1700bd0ef0ab2410f30df2ca00616b3091640243412842fc2ba2fb23a2e40021a23312813760b52fd27613f50700900000800f3871085050030040194b50f61324375a859e5994ab0000ab4701f58de2760070e00332c925f3432552cb2ca38015d00c3d72aa03d0422601bb14611c35816e24e0bd0ab1a80b73592ed27a2941e818214e18b1a70044b50f613200000f43759e59d59c0000ab1f58de2273ce0711ba30103f0dd2ca0070e00332c925f3432552cb2ca3de14500018607130103f43d43f1801821841b93d700c2b02e811c1460001be1bc1ba58459a35c2f02cd1542ac1e000c2d72b02e83290591a618321b1f71705170ef12a17100b07f55a4b45200044b50f613200a00e3990123710050750e71b51400b011812318d08920a4375a05a85a45a159f59d59c0000ab1f58de2273ce0711ba0dd3d53592491940001be1bc3ce57f3310d32b62b52b42b31191181400e70df2fd20e59a5a259f59d59c59943758300022a0e02282262fd0d321f21e21d21c1a918c10a59a5a85a059e00022a22c2282260db2fd24e16e0bd1770ab5570f30df2e420e13f27643759e5995834ab0000ab1f543b22a8de5ea1bb0712e424e3580bd1bb0ab2601a82aa0b74b42e400711b0e00330f93b12c925f30c00616b2813093452fe34325516435c3592cb2ca39923a3272e63811953760121943312ef0892b71230b01b50750b52ed27a2d32960d32941e822f2b616a2b51822b414e2b320a24011918d1ec11818b1401a70e737100500800000900f20e13f27602418f0f63c43c63c73c501913243759e59a5a45a25a159f59d59c5834ab0000ab1f543b22a8de5ea1bb0710dd2e421b35d1701ff0ef29117132607f4375a80000ab1f53010710dd22703f1853ea2e40352812212532522800002ca3ce68d28106b4b019c3833272e638119519435c3592cb2ca23a0023b63452fe34325516402418f3c73c63c53c42763312ef2ed27a2d32962941e822f07116a0cc18207014e0132401191ec11818b1401a70e70df5060b60f600301913200513f4375a259f59d59c5994ab0000ab1f543b8de5ea22927626c0070351d9,
0x12160000aa4714761eb1b407a1c70d938a1b40000aa4714761e91324b43990390780680a203019802a0673cd02c09305104442658d58b58749f5855843c73c438c3362c727a24e1e228c3493a23052c222e19933d50f3eb2f233827c1ed0d339309106f4233883cb2de4c83ca3c92dd31542a45340f3f33653de3640df1320f618a47e47d47c47b2d01692760001f20ab0f61500064ee2433090090000083933ce12201f13f3670000e12293934814573cb0d34373f63150000e121e22022222422c7393cb3062f41ed3f60000e173922b43720e4375830000e022d20e42e58300036f22d42e4c258300036722d4c24c158300036322d4c15d85830000e022b36f4f45d758300036d22b4f35d658300036b22b4c05d558300036b2294bf4c03680003351f536820d3680001f30aa33720d2dc3680003351f32dc2a13680003331f32a12a03680003311f32a029f36800032f1f329f29e36800032d1f329e4bf3680000aa1f13354be4be3680003331f14bd4bd3680003311f14bc4bc36800032f1f14bb4bb36800032d1f14ba5ca3680000aa3331ef4ab5c93680003311ef4a95c836800032f1ef4a85c736800032d1ef4a75c63680000aa3311ed4a65c536800032f1ed4a55c436800032d1ed4a44ba3680000aa32f1eb4a35c336800032d1eb4a25c23680000aa32d1e94993675940006090e13675985940000dd60874c47f1aa59400074c0db1aa1415940006080db14142a5a80006070e142a1715a80000dd74a6061712415a800074a0db2411a95a80006060db1a94295a60006020e14294a95a60000dd74746f3c15a60000dd6033c13c05a60000db7476033c05965a50007440db46e4a85a40005fe0e14533185a40000dd74331820a5a40000dd5ff20a3665a40000db7435ff3664285a30005fd0e14283175a30000dd5fc7403172695a30007400db2692685a30005fc0db2684a75a20005fa0e14492405a20000dd73f2401195a20000dd5fb1194a65a20000db73f5fb4274a55a10005f60e140f3bf5a10000dd73b3bf18d5a10000dd5f718d5955a10000db73b5f73fc4a45a00005f50e13f62d75a00000dd5f47382d72985a00007380db29818c5a00005f40db18c42759f0005f20e13f31ec59f0000dd7371ec11859f0000dd5f311831659f0000db7375f331636559e0005f10e13651a859e0000dd7345f01a80f359e0007340db0f310a59e0005f00db10a4a359d0005ee0e13de18b59d0000dd73318b14059d0000dd5ef1404a259d0000db5ef7333d736459c0005ec0e13641a759c0000dd7311a70e759c0000dd5ed0e736359c0000db5ed73136313f4ab0005ea0e113f18a4ab0000dd72f18a1094ab0000dd5eb1093624ab00072f0db5eb36256243700074c48f3c81e343700048e74d1e356143700074a48d3c70ef43700048c74b0ef34a43700074648934a5604370004887473c655f4370004867453c523043700074248523055e4370004847433c455d4370007404833c21e14370004827411e122f43700073e48122f55b43700048073f3b73a343700073a47d3a355943700047c73b38c55843700073847b3881e043700047a7391e016a43700073647916a5564370004787373365544370007344772c70ab4370004767350ab18243700073247518255043700047473327a14e43700073047314e47f43700047273124e16943700072e47116919354f00033233033432e32c3383361930d359a00022021e22622222c22422822a0d309354d0001f21f41ee1ec1e81ea1f00930df5990000dc0e00da0df07a3c20000a40a60aa07a0822c74900000083ec21b2c73353cd02c09333216138b38a1312971540bd1e31e11e00ab1aa2692980f30f654d4375945a35a059e0001f20ab0db1322e41aa1410df13f2cb0af41b24e21b4b50f63c81323882d018a1692765945994ab3684370001f20ab1f50f60d33932de4c83ca1ed3c92dd3670df24e38c3e847b47c47d47e18a3b74063882d016900438721b0f613259a5945994374ab0000ab4711f542324e01131b43236c00706b11a0f719c00c34214515d15c3573b927a1e814e36301339f42c1101c10063ab2433d80123712c700546f0f40243fc46e3fb3fa35e00001e0280140102c80024b90d32ca26403a,
0x10740063ab0b90730850006ff7036fa42141441841c03c18618403e3373cd00c0fa07b11e0151a507623c02500247b02636314e01a3cd1743d44ad16607203412404501605303a32c1c93c03664270040030ab34a23022f3624b81a918c0f310a35f04702f0ae0df07a18a0d916956d13216007d0d40a40c24a74a84a94ab0f60001f21ef47132c00c03205d04905003e0ac0a80001be4414454571bc1ba06f47b0241132bd1fc1ba17e0652930960600003024414454574592fe42206f3d80352212532522800002ca2c868d3ce40a43c1500063fe4ee3090090000080b90730851bc26b1930be20b3cd0431e029809116604532c1c90ab0f307d3c034a0470c236623002f0a442722f0ae0d44ab4a94a84a73620df18a13216935f07a0d90f61600001f21ef4716fa3cd15000640a3090b90730851bc19345e3d84ee3cc07c3ce0090000083893cd00f00510a18c1a90030040190431e02980914f30ea1414ad3d416604532c1c90ab0f307d3c034a0470c236623002f0a442722f0ae0d44ab4a94a84a736235f07a0d91604b80df18a16913256d0f60001f21ef4716fa8de3cd0111ae0f80db0d20ce0c452022b22c0050006ff6fa8de00933545e0020bc2930dc5510633fe3d808e0033203cc0000001f294a6ff36c45943a0741bc6fa9142280093ec03f3d80070a01751d31d223613e0730850006ff6fa18618403f3373fe3cc2430009140091853cc00b20428d0db1590113df3ce37737a3da0071753251760a013e23723600616b3090b90730851bc1933fe28137639938300a00500800000900f00032c32e3303326f96ff7033386fa8de0083ce0403ed45e45d40b00b20404f13300a00e0008de0083d43d11473df00b34e28d2480f80000060083d83d114b3ce01138a3993364650125200d527d0892b707f0590b55572fd3cd37100500a32c01a14e3632764b920e10a18c1a91410030040194b80000e032c32e3303320a70db6f95ea5fa5fe6026ff22a32c3cd04a01d07105a01e0140100b600032c32e3303326f95f15f56076095ea0721be3025fa5fe6026ff9146fa8de2293cd3cc4522433cd00032e3303326f90721be3026ff9146fa8de40440b40f42142341432c41841c3cd01133633219500c17811c14515d15c09d09c00223a3c93b638c38a0270171663991930123fe17c1282831100790351a10b302000715b2b90881fb11b1fa0c60bf0690a71c22611c100612d3ab4ee00800000900a3710051bc00032c32e3303326f90721be3026ff9146fa8de40440b40f42142341441841c1843cd2492121940001be4043ce57f3c90243411642842fc2ba2fb0003024043ce6c338c00c24a3df19514515d15c20809c0001be43c3d040c44207538b0402f827e3952061033a700b14f04f09400a00e0008de3eb3de3e23e600814738a00b35028d1f10f80000063e60083d114b33600b19d28d15a1590000063e20083d11493320b300703515b2b90881fb1fa0c60bf0690a72610063ab42c04a01d07101e01401008e0d32ca32002300d20b21c21d21e21f00800000900022c5f15f56075ea5fa5fe60222a9148df32c39f00612d3ab4ee00d20b21701304a01d07105a01e0280140100b61b410a18c2681a91410080004b920e0000e00db5ea5fa5fe60222a5ec27611039f1c10063ab2433d801221737100500800000091440440b40f41742142341441841c4068de21700703315b08811b0740c60691c200608e3ab37645238300800000091440440b40f42141441841c4068de00821746440d4b239907c38952000e00500a07516207f0ff0590b702310a18c2681a91410000db5ec22721646440d4b239907c38900e00500a52007516207f0ff0590235572fd20e18c2681a91410000e00db22a5ec2281b407a1ca0d933216009332c2161b413233e25033c39038f33b2f32f14f10d32175230e10e910e17939331536742a4284493f63f33653de13f56d0f60001f20e113207a1ca0d93321600932161b413232c3c83c73c23b73362c727a24e38834b1e228b4833a23052c222e4373941993914593eb2f233827c1ed56d0f63643de3653f344942842a3675233930e10e910e13f3150001f20e122b21707a1ea0d91612170000aa47147a1ed21607a1c70d938b,
0x10503681324be0f62dc00301900100f0be0003351ee33857e1b72090a80024ac4ad36800300100f0be0003353385840700db5100242bc4d912f07a00224406606d40716a1df46f1ec18a3680f62dc0030190fa29b29c00100f0be0a920900033533857e1b73001ed36f0dd50f1903a210f1ec1180df4ac08b1ba0242442095f01873681322dc01905015e29b29c00100f0be0003353381b73001ed0712090932702a531d3684be0f62dc00094a3351ee3381b950d3fc3a30df0371400cb03f0d609309e1c44d73d11961b100126a36813207a4f94be0f62dc00030133507122b1ee3381b550c0935f12a436f00126a3684be0f62dc0003013351ee3381b750700b5640ba27106b0000060083d03d71475064be19347d03b0bc0ee0dc4523cc4e903c32c4ab4a94a84a700126a0f60003012c903817e07122b1f20a71ef4e919322c03b0920bc08a0ee0dc42f08e0061c211b4e932000800026a4a74a84a94ab0f603c32c1c90ab0f307d14c1a41244270df24013222f0ae0d40003012c903817e07122b1f20a71ef1844e90074e937c3b00063e900800026a14c1a41244270df24013222f0ae0d40003012c903817e07122b1f20a71ef1841824e914e01a36302702647d0553e904817c4ff0bf00000126a0e41060723c034a0470c20b10c00343660df24022f0ae0d413223002f0a40003012c907122b1f20a71ef18418203b3e903514a22529023826c2d90880c900900091441841003e2c803917f5053a30863fc04603f00022b0a70db3394475031b80353b518e2da15b00900091441c03e2c80392c01813b500708815b0330690c607400041c41818618440618203b4ff00c47d17456d0040161a90fa13607b07603436623002f0a44b549b1a50723c00df24022f0ae0d413234a04707a4f90f60c20001f21f01ef94a22b07133847d0df45141f56d0f61320001f21f022b0710a54f900c07b0fa0761a50340723663c00df24034a23022f04702f0ae0d40a40c20000e01ef1be22b0711bc1ba1b21b80a74f80b300703508717b04208a08d0cf06c05c05f00000942c0001842c891440b40f03e0394c900616b30900003c2ca54868c03e40547e47c1930240be0f420b47e47d2ff2281801060c01a40720341243c036642734a23022f01a04702f0ae03c0431c914e07a1e00ab36341f2980f30df0e70260970252db03201556d13207d0910d40a40c24a74a84a94ab0f632c0194b50001f21f01ef94a22b0714570743381b347d0111d11af2e327213c1c03830a61fe34102447e0051802ff00032c32e3303323023382f66df6ff7036f86fa6d26da2f86c38de47e56b1f237f01100706b37c1f42751f30ba3b018500b0064c816b39940d52028137645e20122b22c39a1930ee30916414c04b00a00500e00800000900f00032c32e3303323386df6ff7036f86fa6d26c38de30147e03514a22522329023830a26c0880c90e00074f54151d902006a0360064c91da16f10f0b82bb3160b218616a03f0d61533fc3d73473a318234d0861c633f25c39b04019d25e3a446246515615a3741ef48b01146406b0ba00b4c808e4520e40b114c04b0dc0244b937600900000840d52039900f00e00500a20122b22c39a0be19347e47d01a14e3630260250151802282ff00032c32e33033230222b0711bc3381b32f66df0db0a76ff7036f86d26d66da6c247d17c3b542c14300091441c03e3e70391834f50351b81b73b541518e2da15b0f900900091441c03e3d740c0392c018141500731b15b08812811b0c60690a71c200000f0008de41441841c1841493e303b4c91f751718312a0003d53d929228a0034c80114b24650a61fe00a0053990006df6da0088de3d03d928a14a2ff4b905b46503501117b08a08d40d52006c05f4c90060740b303338a39900500a0073f719a0a61fe0f411a0f724702447c3fe4520090000080b90730850ee26b1802282ff0003021bc1b32f66df6ff7036f86fa6d26d66da00833747e37101200517d0f402447c3cc26b19345e1802282ff00032c32e3303323023382f66df6ff7036fa6d26d66da6c200947d3cd0e40b114c04b0083fe00026b0006df6ff7036fa6d26d66da33718430147c45e0be0006ff6fa00933545e00715b08811b0330c60691c2,
0x13d540b9141853e724308e3ab55230900000900040b91440f4210393ab44d38b04b0800000720a50dd22b0740aa3373014202b619009b4831a523c11e13600094a1b973e71022a0712b504051f51e51d00029228a6722b409216c5051760af18400040a3d541841003e03917f1841d53e70bb00602808e4f63173763d01e106734506e10718004c03b26f23d06d14424b16918a0000af1842ca04a3c10cc0712ae01d0d32b611920e13f1092b511842b2b30e72b414020a1470001b90dd0a540a1f13392260752b30220ab0731a819303a4ed0a800206d45104514404900342b44b11e1094ba4bb4bc4bd4be0f60572194860001b90dd0a540a1f122b42b0a800206d03a4510452fd0100b71a80ab01b03014404900342b44b11e13f1090001b90dd0a540a1f13d44860110f843a2e30ce0d23071c00003d03e614e3da28a0094850ac00206d0534510451440ca1090000721b90dd0a55f522b4743ab01e01400018618440b6075f50392294710650020164510000720dd0a56076de07422b44d12a00b51725e15637400a00e5200008de3da3d50081493743d20933870440c20b40a900c0180470370664b511e15e1b107a09c01523c1871c445102556d0040f520d0260e714e1a70d614010f11816a1ec3a33bf12411934a46f0000aa22b3370dd33807144c00c0151372b02e83290251a60023fb03a1a80ab1c90734e30300064b44f73992430124b508e37138b3760050390780680a219802a06702c09330214d0440850ee2880c20b40a902f23f08613007704d01801a03c15304703706607a02b0ef17119956d0030040f520d00800026b16918a0260e714e1a718218b10f11816a1ec3a33bf22f24023031834a46f0000aa22b7143370dd60638b00c3c32db0243fa0cd0581ba17e11d0490500600a80040194b500094a91407403e3d440a44106f3fb0355e65e45e336d0b300711a0f724700c20c0040000094b524300094a91407403e06f1b61b81ba3002f93fa0243fb3fa0cd1ba17e35e0600022643e83872ed00300401900094a0743ed3d442344145835e1e819714e0851a719b0df21f1a91ed0163e21e23c74260aa4791ce0f60210004563390ab4260d30e10e910e2dd3932de31513f3e24863c74260aa0f60000ab42022a3e20df3e24220000ab42022a0e03e20b52812ca47e08c10816918a10900800932024324600009f0f60000ab22a0dd4220061500e64c30951621312fd1e301e1aa1411a90080094ee24324600009f0f60000ab42022a0e00db3e25dd56d19000022a94a36e3381900731481ce0bd0f607a01a02b0270211000ab0f30ef2410000db43d4564724413393680df0e71a90260160000e045643d22b21f0073251760a023723600018640b40f18418203f21e00639f4c900800091440640b41740f1842c803e21d04a46b0d349a1b54853c047134a21f21e21d21c49e0473d71a918c10a07a0df1e918b27a2c21901c450c3680f600100f0be20e1322dc44d0fe5000a91b144c3e20003353381ed1b507121c1902c20d618b1400df4221c43e23681322dc00100f0be1b10003353381ed1b53003e20b30070350881fb17c1b82b90690a70bf00612d3ab05a01e04a01d0140100d35391b502447125811149e49a0d10ad3663d727a48528b30628c2c219003f3c03fc34a3a304703707a21f21e21d21c41f1411a926929818c10a0080094be0f620e1322dc01944d0cb0fe05d09944c3c32e01914ee36e3d33680001c41b107607b20c41d09e3e219600100f0be0003353381ed1b53000db4221903060530ac0024ad29818c0df3e23681322dc00300100f0be05d0003353381ed1b53000703e21900451df06d0023e23171a81e10ab05601b07a06616a1ec18a1090f62dc0030510a91610fd24917300419136e3d300100f0be3680003353381ed1b53000700dd3e205b06c4c90064ff01304a01d01401008e0d32ca0594744222d738830619005e0f20ac36800800120e1322dc05d09932000000f0be10920a3c12b30e72b41402b51182b61190003353385bf1b51821840dd0a55f15fd06f3e200c14611c0001be1b61bc1ba1b85843ba2bc12f0240022444d93ba07a12407206619016a50f3c11191ec0df5102090a90935072a436f29c29b0fa3e2,
0x11a800701041505f3970845201e427106f0910cc1184f51c027204a3c14d90064f70130e73cc07111900000800f02d18d07014001d20a0df41f0520f104f10b0111721cb29a0052d82f62f556d0f613200028b5bf1f20a522903e2c94f622330a5050e000f23104f2a60111721cb29a0052d82f62f500028b41840841003e03917f4d901104f17249e48a49a3990123710051230b00890b502310911818d20a0df41f56d0f61320005bf1f21f00a522749e27f04048f1571cc1f10114b207f1710ef02903809305101b0ab1a80b749e06f0910750e727d3c100e39900b00a01237100548a49a0b011802312318d0b510908920a0df41f56d0f61320005bf1f21f00a522728a49e0930fd0380560291e10ef3171710ff07f4614b406f0910750e71b514012318d00e39900b49a0b011808920a00a0123710050230b51090df41f56d0f61320005bf1f21f00a522728a3d549e55a43800e0008de3e23d600549a16a3160660b00a955a09300b02a04407c01838914e4c800e00500a5203630d51620590890235571b42fd01d03436614118c0df3182303c406f09156d0f620e13200041944f5bf1f20a73c41934be4bc4ba2091be05440239d28c0903c40f600041944f5bf1f20a74843c401115a4b219d23300b4612b440d3995201de45e22c0621c91e10ab2690f30df1ec28916a19306600e0054a60fd0a90510820930f00440e548601801a14e20906f09113256d0f639d4020005bf1f20a770c36e3383361f02094615173a812a0002923d53e128a0034612334b200b4644c800539940d2b452000e0820f00003d03d50083e13d921c02501500200c47b36f31d3d11ad0932090160530264b51900040033634ac4ad4b81a918c0df1a706f09113256d0f60005bf1f236e32e3323383361f073120900c01521c02500220947b2491932701734a64a456d0030044b50001ee0aa32e33233833694a07444143c4454571ed2094a609319304422b0e501801a06f09156d0f60005bf1f20a732e3323383361f03d14724860930a40a302f07a0f632d01c1392f016121a00044540f3d947b4845be2f01930270850814be02a13b2bf1bd28741f02b0410220ab0f31e02980ef24156d0003d10db40743d4720aa1f20a547c08f07a05402f19313a20d2dc2a12a029f29e00041944f4840aa1f344e01138a4652af10c3e312f2922630e40b114c0c60691c214313411b00539904e00044a44e45206f1bb3d93013eb28a03b00814a18344b13557a2810dc47e00043a06f03c2ca5481bb30103e40542b1f418521e00018440f18640b42103f21e19320d29e09342b2870220ab1a850d27031d3012bf15444e09106f03a4ed04101c0a81e00022f42d706d4740491440451094510030f50000a50dd22b1841b914401138a4653f719a1fe02442b23300b40d3990122b43714c852000e00500a47c03005202c01931926d3691ab12f1360723c126311e12411929214703420a01c1e02d747401b0ab1a803a0a800206d1440451090030f54510490000a50dd22b1841b91f142b17c46531b0110074b215b08811b02a0c60bf0691c20810063cd3ab2b60e40b114c14e1a712f1360723c126311e12411929214703420a15444b42b00800000f0b91934ba28702250d0912bf4ed30104139940d23300b01237100547c00a4c805201c1e02d74742b400e52002c03001b0ab1a803a0a800206d1440451090030f54510490000a50dd22b1841b91f130142b1ff2b647c02408134602a2930ce0ea1ae47f0111e32480db45f0f10d20c407c06738316918a14e1a701931926d3691ab12f1360723c126311e12411929214703420a05252003001b38900502c20d1934ba2870220ab1a803a50d0912bf4ed0a800206d14404510945104930104115401c1e02d74740030f50000a50dd22b1841b91f13cf47c0671072810ee47e00800900f02c0000a54701f133754803e40548344d4b940d02438b0122b608006718502a1071f40810ee21e3fe08e16918a14e1a701931926d3691ab12f1360723c115405200a52003001b3710050b91934ba2870220ab1a803a50d09101c2bf4ed0a800206d1440451094510493010411e02d74740030f532000000f02c0000a50dd22b40b1841b91f103f44b2363da243000,
0x126829818c10a0df51120a00800000924342c39356d00091403e2c82291bc1b36cc7027140aa3d85ff3f20353f23f13f00002ca2c82c068f3f10353f23f113d26c2d91d200900091403e03b2c840717f3e501143231b36c0050001842c88de14617d2f61101c139f40a00091400940b40f4174233cf03e03b4062f500c3842ac15c15d1450001be58140f1ba5882d812641358e0063e52141781d614215035c3e809c0d70d823d09d00253152f52e51052650301605e03a0ea00800300400110a2681a914119c06b4ee3cc04f01129a1721cb0052d82f62f50000009140db0a733944528b22b29a00c4b50151b315114707b02509e07600400094a44644e1ba43c07153114e01a3630270260000db0a733922b43d52f4b509d47b0a800400094a4454414571ba06f52e00c1b314709e0760001be44644e1ba1bc1b21b407152d00742f31a2a21cd0001862c02c21842c42c603f42f2300903660540340000a73390db22b44f5260b30350071431b80c92241b71b60f90c60bf0d01052071a000621e04a02d0cc47101e0140100080000093cc00f08249021b10a18c1a90003ec0db5f25f66023d72294901bd1931c94a64a50510935254e451f21b56d0f60e50003ec1f20a71f047747b4836fa3361e833851f1934763010620434a309a06f0000aa0a747b48332c3363383341eb5252010430f106f10b0930110511ae0f81595190ce45e22b4e456c21b56d0f60003ec1f20a71f047747b6fa1e81ee3354e445e1931c94ab4a94a807d0e50000090aa0a74776fa3363381ef51f3b524200091403e41c0392c81813b50930440c20b40a901804703706656d0f614e1a716a1ec3a33bf34a46f0001f21f00dd0a751e0930440c20b40a901804703706606707a56d45f0f651d4fa1e334a3a316a14e16947f46f3bf1ec1a718a0df1410ea3141f507c38900538333104e2490044b52123b80010af2c800006f40457f3390390e022b51d1e02d70430530310960a507e4c951b2262391f636107a10808c38708e3203cc00011416918a4fa1e347f0df1410ea3141f507c38900538333104e2490044b52123b80010af2c800006f40457f3390390e022b1f351d40603a01706005805700006f3013390e022b1f35b440a51b0df1411091620b50003cf3ec0e022751a2492124d106d0040010af2c800040443a0752123b851a1a200094a06f40443b3b85191080ab1691a818a0df10a0005ba5b40e06fe5f04064c800b52049a0120b70890b00b51a820a1181090df0f30ab51910835f37100e00500a0232fd0001f35ba2285b40e03d96fe6f822a3e21700ef1202413e20df07a18a35f0d91690001f35b40e06f822a47135f35f16607a1902cb40633751a0d91695230e10e910e31531213f00100091406f2284045b40e12cb3872491641a23b60044b500094a06f40407443b51a07a1c901b0005ba0aa6fe4775195130311084fb16918a0df10a01039308c0001f344440a5be40422951602431c5e800711a0f724700000030291406f2c91841bc2f62fa3002f81b35154061691904fb51403a33a08e32000000094a43a9144561844404441f32292c840454b40b51407a01802214e0ab3630f30df0e70640130740064c907e5134260170310083930009144561844404441f32292c803e54b40b33951407a04301c1e02d70df18c0141393930001f32297020aa5be51300c26f24526e20f0001be1ba1bc2f62f82fa2fc07526f00c26f24526e20f0020962840c053653853711217d19a1fe29d1ac5100030040013cc00f0123710f110b1e51d01c004f2720111721cb29a0052d82f62f500028b36a3341f02c822644e4455120020760ac10c21315800300100f0f110b1e504f1d00111721cb29a0052d82f62f500028b44e4451bb5104152420075004f64d94f50064f708e0710130cc02d07004a01d2ca2fd0081c02721e42713203cc00000f06f0911090e714011818d11920a3c10df41f0520f104f10b0111721cb29a0052d82f62f556d0f613200028b2265bf1f20a522a50f0352fa08a08d11605f0280103171a81e10ab05601b0fd0510930380290ef17101e0360b30200090df41f56d0f61320009141ea1ee1f01f20a522903e0392c817d5000380290930ef05152201b0360ab020,
0x114b5370402511571cc17218301100b4b239901248a37149a00e00500a07f0891230b00750590b50230e711818d20a0005f55ea0dd60722744007a0900410540311901e02301df2d731818a0df18c00094a0e044444f43b22a0aa5f443f0314fb51316942218a0df18c0142ca2fd07e00040e0e044422a5ea1f322643502424429b00c0f70074161120a51111fc44a1a32130ca05d0960ac0532c42fd2e11cf51a28e07c3893830052823251b000d3ae30d3ce28100647e30908c00800900401900132024300007e00091403e40e2280e006f1f35b52c400c4352470040010009141b41b81ba1bc3001834160111f006b2c419c1f912641613d44017500743f24f1972961e807a01c0771e016a14e1692d71ec1a718a0df18c00500d0001861840e01f35be5b503b2c917c18000914814c5f42c40111f006b2c419c1f912641613d43f1d200500d00003b2c900914814c40740d17f43f08c2cb13200091406f4042280e12cb0df20a18c01d01439300040e4192295360405e212522003512b52739800b04f41716c14f0f100609410b19e2f60b31b00a000800924300a00e00091403e2c840e8de3d93da3eb40a17d52700c0990490500f20a83f20025325314b304c0621e13170e80281160171634060350570100e217b4c906c00300408c02701a14e1a71671c618218b0460863a33bf0540902303184b521203b03c16918a47e3ce3200090010b303602000750501d20a3b504a3c142c0064f707111924302d18d0130e70df52c39300000800091403e2c82291f33390a745740f5334b311d0c12e50a115f10c08b0971c402509e07600206513305804b2f636c00a38704e00300094a1842c845743c43e44644e07417d42040a4411bb4b300252e53100300094a45743c44644e0744414451ba53214e01836306401321d02801401026818c10a24300091403e2c82291f30a70db52c0070b324251404401814e3633e501300621d4710280140101a926818c10a0df51e07a50000800000924342c39356d00091403e2c82291f00aa1f25140352b91fb1fa0bf0a726104a01d0713c036642734a23022f04702f0ae0c20a40d409352c5140df51e3930002ca2c82291f01f41f20a703b1e82c05140351b82241b60bf10520704a02d0cc3c03fc31634a3a316a0470370660fe0cb0a90002ca2c82290a70db03b2c01ed52c03514a2252220a710530b01d02d0703663fc3d72303a318202f0371300a30b41380002ca2c82290a70db03b2c01eb51405609a1e150031707d02801b1160ab1631a80350100e217b4c906c0142d71e001c5140b30075053b50064f704a01d07102d0133c120a11918d0e70df41f00800000924342c39300091403e2c82291f01f41f20a550050009106f00091403e2c82291f203917d1f00a55bf51450009106f01c07a51e5111e02d70531901e217108001e03602000713b5053b54320060f64f74fb04a01d07102d0131693c120a11918d0e718a0df3063f203e0022cd0322ac00300142c47e3ce32024300000900839300091403e2c82294441ba0741b33f21934be4bd4bc4bb0003380aa32c3361f151119030605329818c00094a4443380db3060d25204b22f600a03003902a02c09305151951401701806014e09106f0381ba03336304304d02400701307a3fa0f711a21d0412272570ef0281e00140ab0103f224126829818c0f310a0df43256d42602103101942c3934b52db15d1450153b847e3ce32024300000900803e03246735a0022cd0030012ac00091403e2c82294441ba0741b33393f20123714b22f600500a03906702a02c51e0aa01807704d07a02b0ef17101e0360200075053b50064f704a01d07102d14e0131693c120a11918d1a70e718a00800024342c00091403e2c82297140aa0dd43206616a0a93160930cc0642070181b614e05209106f0380350b336304304d14a1fb00701307a0a70f711a21d0410062270ef0281e04710140102411a926829818c10a00800000924342c56d01d3f200091403e2c82291bc1b36cc7027140aa3d80db3f22240351051b802d0bf3fc04a3a33c003734a0cb52c3210933b314e05203813a0a40a30b327436304304d02f00701307a0f711a21d0410062272300ef0281e04710140103662411a9,
0x15714172b828230828e2111cf00018618440e4162c903917c17e00914927a0073d943e4141f82c31ef0114ae2a721012623213d38300500a0923da1760a000d19f19e3ce28100647e30924d19708c1e91c50d907a49f27a24e2c72c222e30533827c2f21ed0d33c234b5230e10e910e1793933153653de36413f00800905732024300009f0007113e71f340a03e0e11ed0073d943e4141f82c31ef0114ae2a721012623213d38300500a0923da1760a000d19f19e3ce28100647e30924d19708c1e91c50d907a2de2f13ea00800932024300009f3643de5230e10e910e13f3933150001f340a03e0e10a622d3c20110942112343081372783751f135c3a916e3111a621b0021b92cb0e630900500600d15058e0951201683481d81001551eb2673bd1ca1c833e25033c2f30d334b19320d4231ea3033042a02a12dc0080090030044ee24300036542842a3673153930e90e14b531200109f36e10e17913f0007113e71f340a03e0e10a734b0110942112343081372783751f135c3a916e3111a621b0021b92cb0e630900500600d15058e0951201d81551eb1ca3c83c73c234b1e228b3941993912f21ed0080090030044ee24300036542842a3673934b531200109f0003e71f340a03e0e10a722b34b1e21991ed0d32503c71eb1202910200070871e61391ea36e35538743707a2c94b50e10e939331531242a13f0df10a45645553920319303d04220d2602463033042a02a12dc00000109f0570007113e70dc1f340a03f38f3cb38f3883f60e90e113f00021e2200e147b36e00c36e4d23d04360040010009141bc3001ba1853550073dc0e03552c92b224d5862d41e92503ec2f14f10d33c600009f2463de42942a3153930e90e113f0003e71f303f18018233945321e2200e10a52c90070e03dc2c935524d2b25861e92d402b27a24e3c60212c222e40719933827c1ed00009f2463643de42a0003e71f303f1801823394530e10a522b3c635c16e1a60021a233135921c3834f232637d3792aa3cc00d00758e57929130e0870951201d81e61555861eb1ca1393c83c73c201a1ea34b1e228b02738839419939127c3372f24371ed46b0000030042464ef00104203d26013f36442842a3673120009143e71f340a30103f3394535f00e10a743735c13716e1a600258246b3553263dc0070872911e61201681391005861eb2671ea1c825038f2f34f10d30000030042464ef0014554563f642a3123153930e90e113f0009143e71f330103f1801823394535f00e10a722a46b2fd07227d3c034a0c807a01b0ab0f30df0103650007113e70dc40a5ba0aa4535f15394883ed00b04028d1571cc1720f80114ab3df39900e00500a3773da3cc20b0070a00001d21d317500091454b54e3da00b20428d0db1590000083d43d10061494ab0070331f42751f30744190062430000af57800042040603803e4a912c0330830074c924308703d04208e0cf05c5523090000090003d191440b40f4060394771934ab4a94a809340247734a46f56d07a51e0f60000dd1f21f01e833633832c33440219340254108f0614a30a30b43a33bf2303180000dd0aa0a533633832c3341eb4024771930de4a64a50fe0004880aa0a533633832c3341ed47706504b4c706351108508102a4ba14e3a01a72fd0750e713f10907a3d50f60000dd9142284074203d11bc1f206f1f153802a01851e14e1a70000dd3d11f20a73d508312c31b0330075395384f50064f708e04a07102d0cc0130b61090e711818d1193c10083203cc00000f0ce1591e43d51c02e33830000dd3cf8de14922931b5320c12124c605418104612916702703b02109023f0861531c601a03c01704d07a5191085160aa40805708c4fb07e5390ab1e30ef1a847f1e11e052201005a3172d706a05f2390280140790842260bb0cf5051d508716918a14e1a718218b16a1ec3a33bf22f24023031800107c3890050c40db13c1f201d20a0064f707111902d18d0130e700808e0b61093203cc38300000f0000dd3cf8de14922917f5390930380fd09106f02905601c07a51e06756d45f0f616918a0000dd3cf3ec47b48348d48f1f25394152420009143d740c41c03e03918153818325100b0403a51571cc1f000e0820003d900600828a3d6,
0x102500094a41944e44643c0713ca07a2652d152336e0e110e3ca2dd31513f0002280aa3623667036f80e12dd03526c2d90073f500000900f0008de00818403e0391801822c42c62c826c0073f51d512708a08d03d0420bb11605f05c00000f0008de40b0081843e04170393dc07c21c1f538521311d3140f20ac0a838900504e0001bb44d4594414453d006f3d02b000621e4772ef1f504b0ed0483d831406512e0c73a90020250a100800000301938718f00100f04e0001bb43c44d45745944144507440b3d13c73705113cb4ba3c732b32a2eb3c60030a113256d0f600094a1bb3013d16c80742281f20a53c62fd0754ed0e70df0f30ab0220170600020253c80000723d15816c80742280e00a55b73393cb0261b43630df1a714e0810270002280e00a55b733943d3c80600024ed4512fd49e1ad21a0df09341f00313256d0f600094a1bb6c80742281f20a51ea1ec1ee1f03c70931731741924ed0600024512fd0750e70df41f02a04400313256d0f600094a1bb3d16c80742281f20a55b63c64b353221204616705402703b0861c609001a03c02101707a4325164061e807e05708c1974084fb3c200124301f16918a14e1a718218b3a33bf2303180df10a0103930002294063d103e40440a0082c817d42040e3c21d635c2ad09c0d709d1a33a938f0460610685270270170310213c938c05203908119338304101c02902208002a4be4bd4bc4bb4ba02c07a4325143d50f600401900101f14e1a73a33bf0ab1a80ef17101e1e02d70140df10a0103930002294063d103e40440a0082c817d42040e1f23c23870a552e09600200300094a40e4574454410700743a905802408b1ab04900c4b51b319617f1db0a10150ec14b06d09e0b202505523a00401900094a3d140a6c257e44143c44607138f3f500702c50550034b50f01c1e02d701408a08d03d04247705f05c56d0f607014001d20a0750064f707111902d18d0130e700808e32045200001f0b61090001f20a50dd2293d93d10083d522a40b3750400eb1253ee10312b40c12814922329023830a0880c90e000700b1b04c841700e00a28200d0004084104181863d90081840393d540e18018228a2c934b08303512c0b30330071d52fa0bb11600000904203d05c08d08a05f0009144063d118403e03940b4173294770b90730009144063d10396ff7033372e808321d0c500091440b40f41718403e03b3d14062b000c2b02e83290001be1bc1ba1b259a2620e64ee0062432621423e835c2ad0d80d709d1a33040170311140211930853a047c08124e0044b84ba4bb4bc4bd4be02204102b0ef2410da0080004c300900f02a21c07c38900502c1211171e31aa05201c1e029810d0561e126903001b0ab0f341f56d0f60001f20a50db22840747224e0a10c752e0020550480634b50030001f294a9143d122840743c36c33645744544107430424400c0241fd22814707b0ec04814b0150c007605502500247b0030040194b500094a3d145744544107440743c44e1ba30312111741f07a56d0f627a1504ee3cc21b1e31aa0c80000007110db48803b41d9143ec2c207a1310de09527b0c800071148f48841d4231f327a07a0de0c834a3c027a27b0bf00605f0840c40db01127616207c38900517c00d00809f20319320d2a12a03032dc3041411f13753a90007113e71f340b03e0aa47b0e00db0092c92762fd04a0720004530e022641d60227a2fd04a0723c034a0de07a27606440a27a13a1d727b0fb0a72610bf1c115000605f1282830841e52c50c40d21d02e21330084ee24300009f20319320d2a12a03032dc30416207c38914111001237100500d0007111f340b03e0aa47b0e00db0092c96a51472762760723633664273623c014e23022f16934a01802f0ae0770c80007114530e00db5b55c55c95b70a727629a05307a2fd01c01407e09f18c0001f30aa33947b0e00db22628b40e27a20319353920d27a1e30ef1e11e01aa24126929810a0df1ed38f0573033042a02a12dc0007113e70dc1f340a1ed0071f427535625423409401127a3751f13a921b4ec4461b90054930e600d00658e1501d81200955471392971701311ce1540084ee24300009f0007113e71f340a03e47b48348d48f0ab27a0072ab325,
0x10bf20b00000942c00d1fb14a0008df91403e03b17e6a041c42323036644e01d0002290db0aa1f344f4193f607c3893830050003cf3ed8de3f43dd45b0b52fd4400003cf22a0e02283dd0df4083930f30ab01b0570001f30a540a2292e103518e2420072f600000900091418403e17e1822c22c61468de2c82d103518e2420072f608205b40e00000917b0e200091418403e69717e1821463d828e07a08115406413901a00040f47b4074726fb1f327601131f1d01cf2e100014e51d52721721d0e80642760560811ed07a02709b29a19320d1541392dc2a12a029f29e42314e2373631b002600702534a11a0f70153c000c07205010608b1fe0cd1c00c40d22721330111af13c2172303660340c00050000043cc1cf2e128e3832573651e02981e126903a10a1090450bc17d41605d29d2270ca0ad05318c18f1823d70d61863f400200300100f0f42d10002ff6cc3cf40f06e0db22b6d33d36d71ed0f80ce0110ec09421723400517d1cf2e128e3830f42572d10002ff6cc3cf40f06e0db22b6d33d36d73ea21715826f00429d00100f5354673830f42ba28417d0002ff6cc3cf0752d121727b0aa0e80fb1f60641d70de02905610711708118907a4f002709b18150316716803b19344e20d56d1541392dc2a12a029f29e42334a3c00721a509e0fa1b323022f18214e16900c3664273d73633620320341240d60ca05d0260450970c01a41860ad0550bc00218f00300429d00100f0f42573f40a60ab0f305318c1e02981e12690161a90ef2411e31aa0002ff6cc6c33d33ea6c56d36d740f06e22b0db0742172532d109629d00100f17d07c38919a1e51d01fe1c02720112102322562e11cf28e2570053830f40002ff6cc3d303f3cf2286c840e4452530df10918c0b601439300040e4052292dd24f26630c07a0f92d10071dd58619325033b20d0d336e4f12462dc2a12a029f29e2f40e10e910e17913231542a3f63f313f2dd0000870981e643d3ac08e0af35300040e03f2ff3cf6c86cc3d36d76db44543b2282d107a07701c2460fb07e42314e36302602501534a23018200c3c03663d70500720340d60ca05d08b1060c01860ad00218f2dd1691e003a36229810a0df10904544000300438800108e0af35307c3833890050f42573f409600040e03f2ff3cf6c86cc3d36d76db44543b2280e02dd4543210f61e02980003d83d30db4744844884721f24231584b70001be1bc0096c80e022b0752dd4b74d13120022dd0bc0030040010af35300040e1bc2286c83ec3cf6c344506e43a25300b46149a5200121281271b708411000a00e37100539752452a52b0008de68c2c12c925242f22125325228000018603f18468d2212dd1dd16619042e4c24c14230d336e07e0e10e910e17913231513f44000094a40e44543a3cf3ec22822a2dd51a2fd0003cf3ec22822a0e04400020960bc0a50dc00007240507440e44543a30143e3553870010009141bc0741853004374523cc32008e00000091403f40408e4b514200094a03f1bd38814247e33121206d3252813760b500800000900400110903b03c16918a00091440e3390aa4450e00dd2280a72273254060170573fb0b74e34b407f43600608e3250fb0fc4160633553870210a50ca05d3ea0960ac0024174b50080030010b90373a33bf07716918a4813882d11dd0750e71b51400b011812318d08920a3760003990123710050b510902300091440e3390aa4450e00dd2280a72270743250075053b507902006a0360aa04d0ef39217127b04734a46f13a02f2303180fc0373a33bf08e0fb07716918a3760b51090000009140dd0a72277141841f31820396064360930300575190170ab08b1a805811d0b74e30064c84f721308e4520ad0b80dc0a514c0483875101a40555310bc0b200800156d0fe0c204734a46f0a302f05409023031804401802701a14e1a703b03c16918a18123f22f2400460863a33bf00e37600000b0123710050b510900a49a0b011808920a02300091440e3390aa4450dd0a722707407141744039250e0a611202424400c3870321130a51111fc0ca05d03e0650960ac0040191094b500094a40e4450dd22707445706f3ea0070c93251b00d030d00018640e41018418203b3253870b109c5310c0,
0x10130e700000808e01f37509d0170220ab1a801007a03c03b16918a4220452120b61090003390dd1ba07522940a4573f201709d02235c0ab1d61a809c01002737508134e02a3df00b4b214f01209410b3712f600500a06703902c5140aa0290ef17101e0360200070d73b55052d442c00402e14e1a701d20a04a3c10064f724307111902d18d0130e700000808e01f10707a03c42204503b2120b610916918a0003390dd1ba0752292c837512b0682200610400464315e138f3f50270e208106c02a3c200b4b214f0d209438c5202f627200e00a03903002c5140172e102901b02207a3e52490024b500300401900147e3ce32000914e1a73a33bf0ef17142219901e0360200073b550502d18d0064ff0130e742c04a3c100001d20a24300801f2d40ab1a801000022903e2c83390dd06e40a1ba0743c253105404602709008601a14e1a73a33bf23031800094a3390dd1ba0710a73e50240a62444b400c36c1111fc0ca05d07806819803002c0a20670960ac3d551402f03706613007703105707a3e55190220173f238738603221204b11303e3b806500401900116918a18218b16a1ec3a33bf2303180ab1a84221992d401e0360200073b550502d18d0064ff0130e742c48e47e3ce32000900001d20a24300801f0df10a01039300022903e2c840a33906f36c5333d507a06e1e13170281161633f50e206c3c24b20d204c5202f600a0f20a60f409902400c3fa0490501ba17e0a83fb06000401942219901e11303238603e3872123b804b0652d40360200073b550502d18d0064ff0130e742c48e47e3ce32000900001d20a0df10a01039324300800101f00022903e2c840a33906f4413f21ab00c02411f0992583f80f212e04c0621e13170281161633f50e206c0142d71e004310d0524614c800b0a648549a4b452036c00e0050c30780680a21980f003002c06704702f0370661303d551e07705707a51902200401916918a18218b16a1ec3a33bf23031834a46f0ab1a80df10a39301011338704b03602000101f0002291842c840a03917d3390aa06f6df0741b21bc7026fe3e543242602101f00022903e2c80dd3394562d400c0990490500f20a80023f24b500300400101f00022903e2c844144d4440701ba0742c24c90100141a82d70ab1e04784545140f62c23070f10c42310d237310b1332a62f60073b55050064f704a01d0713a302d1820133c120a1193bf18d18b0e70df2723f438339342c0b512247e3ce32024300000900801f0003cf22903e2c88de27251205443519909053302107a4320291081210aa4fb08c0952dc4bf39312247e3ce32016918a2303180e65300094ee0ef17101e0360200073b504a3c150501d20a42c0064f707111924302d18d0130e700000801f00022903e2c82263ec0dd28b1f32c20112721ae0f81591c00ce1fe0ec10605500247b1ac45509b2c23e52d40271140210310174b54fb0da02b0410224aa0d912142327608c0952dc44014e36301300621d4711e305a0ef0281e00140ab0101aa1412411a926829818c0f310a4bf00300400147e3ce32024300000900801f00500022903e2c82268de0093ec0db2720021063140e41f538700300094a3ec07445941d4521bb4550a73f61fb5120350d20b32f600715b1b82b90c60bf4bf42c3e50064711a921d01010a0282682dc15413901418c0310411e02984fb0d908c42347e3ce32024300000900801f00022903e2c82268de0090db1f31f041c3e504a2b23c02d434a0002290db1f30a54892d44903c031634a16a3fc0470663a30c30a24781c03071e40c42723732711330111ae0f81590ce02a01807a1171215140f601f0ab0f31e31aa0052ff00022903e2c80db4720093ec1f24405140f64232ff02c01f05a14100022903e2c80db8df2ff07a15452c13901f01418c1e029800022903e2c80db0a41f342320c02400c2bc2ff1360fa1061a509b27a34a3c004a4230a73f601504814b02505500247b30302103101702719327620d51413b2bf0bd1bd2874b502b04101b0224aa04e0f402c0be0f00820030040190010ab0f31e02980ef2411e31aa3e50064711a900000814e36301321d01010a01418c00d02826820b01f0008df22903e4230db0a52ff0b300703515b2b90c6,
0x147b1f30a733930158906f7024670930a40cb13802a04402f03713001807a56d0f60003d147247447c4840a41f245c1d635c13709c09d0d70001be3eb40645744143c0754570062b03ab0803fe0851010b90080000009143d17156ff70370b6fa40b1843374400242581110d10ad20c09905d00c0490504560150ec04814b02505500247b3c74b54400272762b000611404c03101702121e1933ab3e720d0e807e0570aa2dc00800000300401900113b2871bd2bf0009143d547b3eb3d14727155d16ff5bb7035bf70b5c77170aa1f32bf3ba26d29c0241ba17e08b00401900094a4411bc1ba0712f63002fe58445635c21413709d0d70001be3eb4214574410754403033c700094a3d140b45744144544d45940743c44e07441d46440d5200ff0590b726818c10a0df3f231500a00500e3990230002270081463f23a217201100b48a49a27d0891230b03c120a18d11800a0053833990230002270081460dd3f23a23ef0114104b200a0053990008de3d03e61480080033eb3ed27f04048f1571cc1f100e0008de3e600800328a14b3a20790351a10b30200071431b80c92240f91b60c60bf0d01051a020700624300800000900091403840c41041c3ea42103e3864615201dc0cd00e0008de0036d56c92ff3820020f21c40991b100007207443e44d1b51c400252d0a814611c0030044b500094a44107444644e1ba58438004f0110402a93962c63a80ff2511f73171831e10590562d709a1e009301c21a49e00e48a12318d39900b0123710050b510900a49a0b011808920a0230000dd1f42270a51ec1ee1f01f235b49e03901c0291e00ef2d717105907f4c84b45200750e71b514012318d00e39900b0123710050b510900a49a0b011808920a0230000dd0a52271f23d52cf47e2813760090000081422990b52492ca06d4d12120000751be5ea22a43a2cc18a1df0df1904ad31200094a07522a43b3382b31ec3a20df1904ad24520824a35151805c00000131224314200f00d03a09d17833a0001ba2c907522940b1bd03924534b0120520670930440810a907e09106f02715210701c09c07a1e01d603c2d745701d02d16a07014e0131694c420a18d1ec1401a70e718a0df4e14e222a22940125b53e47212903b01737100500400142d3122120b644703a09d17833a04203d52008405f20824a35151805c24314200000f00d0001ba2c907522940b1bd0393392453862cf06a3f20792a338229d21701b0ab1a82e101002e0064f724307111902d18d0130e700000808e01f07a03c03b16918a4220452120b610900d0003390dd0752292c940a2174883ed00b04028d1571cc0f80113df4ab3991951582453ba14515d09c0274f608121a04421700402e14e1a70cc11801d20a0064f724307111902d18d0130e700000808e01f00a00500e00d2e109d0170220ab1a801007a03c03b16918a4220452120b61090003390dd0752292c940a1bc2172173a648d00b3e11370d702102b0ef52203602000727305b0980872e71580bb06c0cf3ba0280143801513172d72cc0541e11e016708f05601c1880a309a06f1380930302453e035b2b300402e18218b23031842d0cc11801d20a0064f724307111902d18d0130e700000808e01f00a00500d2e105107d01b09d0170220ab1a801007a03c03b16918a4220452120b61090003390dd0752292c940a1bc1e82172b423343800e0008de3ea0053e10074344162fe1652450a000c16c17718409200024311c1460001be07591440c41041803e0392c940a5841bc1b83d524500c2b31773390300930b40611b304641d00402e3a33bf42d05107d01b11c14609d0170220ab1a80003390dd0750a540a5f01f21bc1e84472b33994b40121980a207806802a03006709306f04418815208f06101c0811671290540461e00272cc20815135b2d709c38224a2ae3e14c41d614e1a718218b16a1ec3a33bf23031842d0701400cc11801d20a1bc0064f724307111902d18d0130e700000808e01f10707a03c42204503b2120b610916918a37100505107d0003390dd0752298de1f25bb3eb1bd38245c1671290540460ef0272cc20815135b52209c38224a2ae3e12141d635c0d716800402e0701400cc11801d20a1bc0064f724307111902d18d,
0x129f06401814e3632160df3251311550950e64ee4523090004c321b48f0093154b30570870980cf0e206c4b500100f02300003922740a1f340f0741b54b40400eb12522010312b0891233663fc2303a309008605404607638f00100f0d500b4c805918c00e04f3f20b710a00a02348f02701a14e36321600022757e6c240a0a73390db4415930713aa2d70591e04c804300b0310ba07e3250100b70750b53aa0e731500a00e00f06b04f3f248f02319320d2dc2a029e2a129f00022740a1f30a70aa0dd32510807a1694c518a0df45731508c0950e64ee4523090004c321b48f00900f0230000392271f35ba0a64b307a13101b1e30ab1aa0f30005ba5d30a60db45716c0a00920074812731630e20980870bb11606c0cf0ed0a50d10ad09905d00c04905008b0150023cb3c60600580634b54573c802104c03102a02b06e04124e41f07a4b314e0ef07f1e11e03a13632411a92692980f30100df3390e73df0752c756d0f63153f200000300400108e45230900948f00f02307310000003922740a3394411f23393ba4e214515d17709c09d4b327c02701a3c900438c30900938301900100f0731003df3f248f02314e3630df0e73150752c700003922740a3394411f20a74b31030890eb36604023012522009012b0541230763fc07b3a300c0860490500a101504608b02538f0020600580634b500300400100f0731000103393a10f300b4c805918c00e04f3df3f200a02348f02701a14e3630df0e731507500022757e6c240a3394411f23d10a70744b300b2c70ba4b200a00f02306b3f248f00003922740a1f23d02c70400eb1253ee10312b40c0891231b53663fc3d72303a318202f0371300a30b413809302a04400b0184c814e0d505936321618c00a00e04f3f248f02356d0f60002273d51f21ec1ee0a70db49f0f30ab0df0222cf3150002276fe3d51f20a549051a01207c31538937100502300022700948f3e205708c00040440a0e06f86fe22822a3d91f33e20245ec5ed24429c0194b500100091407406f2f62c91813001b74881ab02400c11f2583f803204b0a61130f212e03e0650025314881c404c0620e80361160201e11630073174814c93b50ff05b4614c80b73aa0214360e209808706c0cf0064b507f4f745208e2124b204f27b0541d70460fc1670270640fb03b00b3f204709049a0ae0860371c601a01807703c01234a23008922f3a30b018214e0751690b546f31820a2403bf11818b1a70e718a10900a00e37100500800000300401900100f0230002271f30a733940f0dd0b500216e03e4b30c117700300094a43c43e44644e3ea0741844573d52c840a17d4201bb48808b05811d3873e50023fb0174060574e333931500300121203b03c0064f70fc0373a33bf4520120b51093710051d70ae22f24006401814e1a700000808e0fb07716918a00f0230002271f30a73390dd5f03aa2ad2cd3e50023fb2120171dd03b1930734064880300b74c80522c704d0394be4bd4bc4bb0e507709008603c51e01a07a35b0f600300108e30900900e16918a14e1a73a33bf2303180ef17104f3f20120b51090df1a907f3153710050823aa0009140393ea40a2270031f22c748116305b0e211606c1010b951148f0621e13a13172c710d0ff1c70104612193394880431e02d705932d08e30900900e04f3f20120b51093710050823aa03c0863a33bf09023031807716918a0e501a14e1a74be04d03951e07a35b0f60ef1710df1a931507f0009140393ea40a2270031f25be2c70c10973e500212e04b0ed03606302010100711618e16348105b0e209808706c0cf4b532521204c03103b02100000300124308e3090090120b51093710050823aa03c16918a04d03951e07a35b0f60ef1710df1a931507f0009140393ea2271f23d870322836c70b33948f05808b11d3870025323fb21201703105404603b0270211930734060300b700300108e3150e54bb4bc4bd00091440440a2276fa1f16f870470c5b43347157033d448807d01b35b0ab1611a849e0b70392cf0290ef1710df1a931507f56d0f60003ea2271f20a535b0352da24226c00924342c00f0008de00803e0392c82c62c448100c3c32db0044b500094a0741ba1b61b82f746b22707e35a0431dd000,
0x10744360242580a51110d10ad20c09905d00c4173ea0a10150ec14b0250550040190d502701a14e3632164b500100f0230002270a73390db00541640e44d4450740713ea0a50240ad1ab36926d0ca01900094a40e4450740712f62fe1b941736623008909049a0540b00c03161fd16a0241530ed1290d118724429c11f15e01900100f02314b0ec05502701a14e3630d52160002270a73390db00541644d0740711b73ea00c38711f0320ca05d0a50f203e0ac0960044b500094a40e44d44507445706f3aa0023ea4170310431e02d70590214c843621200b07f03b0ba4b203c07e0751690b50e718a00a00e06b04f3f20030014e345248f08e30900900f02303d05c19320d0bd1c73921481c92a129f2a02dc29e2c70000392270dd0b510807a1694c518a0df3393154e345248f08e08c30900900f0231482c71c90000392270a63922bf0da02902b05606e01c04102207a0bd14e0d51e30ef07f1e11e00ab3632161aa2411a92692980f300f0230002273d51f35bb0a60db33900c0ca11f0990ad0d10a50ed0150630254b555c3c73a94b847732911444002104c0313c808124e0da02b06e04102a14e1e30ef1e11e047141f3632161aa24126929818c4b23920df35b2cf07a3aa0173392c756d0f631500a3f20000040014e31c945248f08e30900900f0230000392271f22c738a27d0892b73c036642734a23022f04702f0ae0c20a40d449f47200b4c807f0591a918c0df3aa31500a00e04f3f24e31c945248f08e30900900f0230000392271f20a73aa04027f22033f20612b34d27d1230b03c03fc31634a3a316a0470370660fe0cb0a900e04f3f248f0230002270a70db0051ed4723a94170310431e002106c2d704d05b0520590ef2124c817103b00b03907f03c0ba4b21693d551e18a00a00e00106b04f3f24e326c08d03d04205c08a05f1c908e45230900900f48f0230f60173392c70000392271f20a70dd3aa0024173ea0310431e002106c2d704d05b0520590ef2124c817103b00b03907f03c0ba4b21693d551e18a0df07a32549031500a00e06b04f3f20030014e326c08d03d04205c08a05f1c908e45230900900f48f0230f62c70000392271f26fe33951e5110df07a25b3254904722c73154e31c945248f08e30900900f0230f60000392271f23382c704d0800ef06a17107903907f5114b24ba3d551e0df33907a2c731500a3f24e326c08d03d04205c08a05f1c908e45230900900f48f0230f60000392271f23386ff2c749f0fd0910620431012e832908501a28714e0d51e11e036321626929807a2c74e308e1c945230900948f00f0230f60000392271f23386ff0db33944008151102b06e04102a4ba14e0ef1e11e041f3632162412692984b20df35b2cf31500a00f0233f248f56d0f600022718440b3d51f23386ff0a52c75114ba41f07a2873390733250df0e73df07556d2c70f61c90233153f248f00003922740a1c949f4a84a519322b0e501a14e3632871bd3250df0e70753153df3f248f0230002271f23d13363380a72870173393250df0e70753153df2c73f248f0231c900003922740a33933949f07a07d0514905190f60ab0f30002271f23d50db6fe3250023aa0ac07b05d4bb4b44b802706401701a0181c914e0ab0b73632160f310a0df32519320d1311554b30950572dc2a12a029f29e31500308e3c900438c3830190010e64ee4523090004c321b48f00900f02300003922740a1f31c905845608b05000c1470a10150ec14b3aa0250550024b70030040d502701a14e3632164b500100f02300022703e57e6c240a0a73390db4410741b44bb00c1d614515d17714611c09c09d0001be3d544140643c0754b800c1472770a10153aa2cd0250024b74b44b500308e3c900438c3830190010d50171c90ab0f302701a14e36321607e04303119320d2dc2a029e2a129f1e02980df3251311550950e64ee4523090004c321b48f00900f0233154b305700003922740a1f34440744b40c70ec01502400c3fa46b3870490500581ba17e0a80600040194b500100091403e40a3d144143c0741b406f4b70833f512c1630331160070e82e006205804c0600f20023aa07b0990033c900438c3830191e12690d50171c90ab0f319320d2dc2a029e2a1,
0x12310ce4de0f800024308e3090090000399142c940640800918218014b25a00b14f34e09410b01137434b40d39900024308e30900900a00500d0000399144084104182c928a3eb40e1801823d53da00824b0930910fd01c0561e01e12d731701402847732924a23b03312c08351402a04424308e3090090130e756d0000393d19142290dd0aa0a51f25b623d51441e02a01208127250502724b23d25a21f37100504e08e3090091c914e1a702d18d01d20a56d4220000393d19143390e022922a0dd1bb1c94060170574b701047725900202502707701a45c07a0b500308e12230900942216918a0130e714e1a718218b3a33bf2303183871c900115c0a10000393d19143390e022922a0dd1bb0a425a0964350a50002260e05ea22a3011f306f40e2590310410ad1e02132d734b5200a501403d0424e347705c24a01213502a04416d08100202735723d23b00000324308e30900914e1a707014002d18d01d20a2553871c900137100504e03312c0830130e70000393d19143392290dd1f41bb43a2c90a524b09307d05101b0ab1a82e10100002290dd1f40a51ea1e81f040a24a0220ab0171a84b701047723d00202500308e3090090130e73871c900115c0a10000393d19143392290dd1bb0a543c23d0410311e00962d70a50140003392290dd3010a506f40e23d0072730980870bb0cf0280143172d71e11e005601c09a06f00024308e3090090000399142290dd17c0a51eb23b09333509550b50a5095080001f44233ed5d222a4fa1e349d47f2bd05a2392261f53f42723c923a07a00203c3b603b00300408e16918a04e1643870013090090000399143390742290dd0aa1bb43b21f4b80173df02223b2f607a0a115804e00703c0ab3753b550542c01d02d1691a821742220a18d18a0df10a48e0102fd22921f1c903b2123120b500000400124308e3090090000393d19143390751c941f06707e10701c01207a3714e100538440421b00d03c1a31b95301691e00530e600c36229818c3e84af24c2152b12790df1bf0d81095550450040014ee24308e00042d31225925a22922a1bc03b21230900900003991433907522b2293214fc37223e34a23007a3c03664e107203405412919b40449b15120823b03c1b94fd2ae24a4481693c50e600c36246e3e84af24c2152b12790df1bf0d81095550452fd21f3f10364933b23510b30204464452745180073da1751d31d24124130b50040014ee24308e00042d31225925a22922a1bc03b21230900900003991433907540a40721f09d17803a00c10a4af24c2152b12790df0d81095550452fd21f0360200071d24121c903d04205c0b500000400124308e3122123090090000393d191433907540b1c90df1a90e701e0130000e040742022921f03300712c5e90833750df46a18c5360142fd21f22809c0d726e15c26223d2ac24b1c94773290b500000400124308e3121bc03b21230900904203d05c0000393d191433907540b4061c90df10a10903a0452fd0142ac31009d44a1780b531200003933907543b40b40e1ba1bd2ac2453752fd0df2f418c0b531200003933907540b1ba1bd4455f42ac45d51740b12a00b34e10b01134b33202d07012818d1402900df08818c0075360140332fd12c5550835200d840d26c3994e300e00500a4af15804e0b500024308e31221230900904203d05c08d08a05f4770000393d191407540b4061bb24b07a06e03c1e116931718a0df18c0280142fd04c21f23d09c24b14500c1d64260d726200431203b00022694a33907543b41640e1b21b41bc1ba23d0142fd43f21f1511a309c3e627715d31200022694a07543b40e4560aa1b71d643f0144e12fd22b55519b0d81511a323b2793282ac01542d31225925a22922a03b0002263d194a33907543b33640e1b31c900c2ad2ac1d614515d15c1a309c43603104c00704306203307e0e812c47732902706400b01a0180834c814e0d51e11e005936321626929818c0df0b519320d0bd1c73921482dc2a12a029f29e2c726c08a08d03d04205f05c4e31c945208e00430904f0010090003f200f00e00a48f3150230000392270b500c0f738711f0ca05d0a50f20ac0960023ea4b500300400100f0230002270a73390db00541640e17f44d445,
0x140d39938a07c2af10c3e33854550c112f2922630f252e03e0021a40e40b114c18111402104c0310172dd1890da02b06e0410224aa07a09b0ae1931d727a3f620d2dc2a12a029f29e0030010ab0f31e12690ef24105a1411e31aa1541e029806913405b10409801418c22f4270711c211b00a00e52008411503d01010a34a3c004a0c614338900500d42c28f2ab02826801f0002290db03b1831f32e11391540f600040f47b0ab15452e44b18102103101700218902b0410222ae07a09b2dd4b50ae33d1934961d727a3f620d2dc2a12a029f29e2e100300101f0ab0f31e029801e1a90ef24105a1411e31aa01d06913422f4270711c211b34a3c004a0c614340d23300b00a4c805b10409801418c2b452008411501010a03d00e00d1823d707030b22316a3160cc0002290db1832c903b0083e03d33e340d0aa2ae2622141373280d71512e109b18102133d19304d3c449903821a0930a90d419813839c47339b2be4700660ae1300c823f1531c607a2ac0040010ef24106913422f30b22356d0009140db4211832c903b3d95ff73e28a4880083e014a3eb3d33e34744780aa1f22e100c0fa07b11e12f29226344b0e40b114c2dd03203e0022ae4b50030040011c211b0691340c61430009141832c903b3d973e28a00814a3eb3e371044e22a45744a4520742e12595ee1ab26d4161913874b50010009141832c903b0743002dd4160b110c07b0c00762b500100091418341973e3e371044e22a1bc0712ae00223a3b800300094a40457e6c207443b23a10d41f0561e12690000db3e01f41f20a52ac2f501237100500d21d24300091440b40f41742340603e03b0092804f621a2ae24a01423b0cf05c03309803d17526e2ac1e71f61171e347f05a23928022611031b3f43832720050f406702416438c2842fc2ba2fb23a24910721f07a00603c4f703b0022431903b808e56d04a07102d0cc0700131df1690b64223c111918d1181400e718a1090030040194b500800001f00094a22a07422943b0dd21f0f124805b01106c3d60141e42ac41501f00022940c41c1f403e0390a51f014e2c90091482c01461812ac2d70141e006c01c05b4f60f10d210b0064f724307111902d18d0130e700000808e0b610901f0002290dd0a52c90091f21471e700606c4f705b07102d2d411918d0df2e10132dd08e2ca1d62fd05943f4262b34475551e70d71a315109c0d806d31202424411211100800001915d0502773e621529b29c00100f08240e0003d83001bc59b57e1841b71826cd1d600703308707410443405b00621d4710280101a926810a00800000f08240e0003d83001bc1841b71822fb5f522940f03e4060db2e114e3633680df0e70000e043d4564413395ed2dd02436931901900094a3002f82fc2fe1b92592df2d400703e0f711a03202400c46b2444160ca05d1121111fc2590ac0960023e52084b521203b03c0b507a00601c4f71e007102d0131692d711918d0e718a2f40df24303118c12208e5130142dd3930000030040190010af35307e00040e3390aa3d81f322920802424429b01900094a0743002f82fc2fe1b72443872080010af35300040e3390aa3d82290741bb20808c1080f60004044700ab2c70a909315204405209106f1290813e401c20807a2e603c02746638303b09c2a31582121950021c90ad0962f40312c756d00300116918a14e1a718218b16a1ec22f2401e02d70064f702d18d2430711190130e700000808e2dd01f04e2132fe0cc1180df18c0143930a500022940e1bb3d83393010aa20809305207e0d40a91380440430ae06613001807a04156d00040e47247447848047b3d80aa7022c707913c06a1d15220110ef4e00292c503828324a49205c11b03d26e2ac1211171e347f05a2392802260d231b1103f438301f00500d0130e707014007111906f01c1e02d70df18c3930000390a52291f42c95f428a3cf2ae06a07952213c0ef1af0290110383d624a1e405c41504208e30900901f00500d0cc11804a3c106f01c1e02d70df18c3930000390a52291f42c95f40091481462c01f01812ac0070e003330a12c2230832310ce4391ae01125a00024308e30900900500d0000399142c940640800914814618218026e0070e003330a12c223083,
0x10aa3e341974247207444f3365114ba0000aa3363381f13285114ba0931731741921ad0541be30a44e2920b110c38700356d00094a0db0aa3e34194840741bb32207808f41f07a09056d0000db0aa3e34841f270d30a0022920760000720745936d744e2920113363df4ab1951773ba17817c09d0bf01704a5193c039905114534a3e601209309c32115111004402707813a0a40a30541c101801a02f0900b607a3224ad4aa00400101f01010a0ab0f356d1541e029801418c00a37100500d23036601d0a712814e3630131a40002290db03b2c93e30751f02622141373280d71511a404618109b02119304d3c449903821a0930fe0a30d440339d2c130239c08604702f0ae0c809023f07a41f30a47822f34a3a34273c03fc23507104a02d0e02610bf20710500728317c1b71490423a73503a525e23311539500b0840402b42c640d1571cc1721f12a92a81f02232f41271c327324308303328013e0c507400000400101f01010a0ab0f302826801e1a90ef24105a14156d1541e029801418c2ae00a00e00d23036601d0a71280002290db03b2c93e34061a400c1361b312f0dd1fe0e324429c33531011306500230b0f73871a44b50030040010009142c941903e3db3e73df17f41d41544e45745244a4460741a43fa26d29c38700100091403e07430006f2f929c0fa00c12f1ab2bc0044b500094a4520741ba1b206f1b42fd33500c2592440044b538700094a0743001b21b42fe2f82fc2440244cf4d05eb20c0194b50010009142c917f07430006f2f61b531007b52d0760001be44e4461bc1ba1b207130b00252d52e0f73871a41c416704618102104c03101718806118902b06e04102207a09b4b50ae1934962ec0fc1d727a3f620d2dc2a12a029f29e00300400101f0ab0f31e12690ef24105a1411e31aa1541e029801418c3a33fc02d34a3c004a22f4270711823d70700002290db4193eb3df17f41140d41d4154091f330a2f504618102106118902b07a09b0ae1934960fc1d727a3f620d2dc2a12a029f29e30a22f42707126145428318234a3a32063a73d73c03fc27f39507004a02d04030b0c60d01a046022315b1d40f95673a423300700b0872b42c61041561cb2111ef05b0112e101e1a90ef24105a1411e31aa1541e029801418c00a00500e23036601d39900d1271c32732ae00001f0282680002290db03b2c941900817c18414614a2232622141373280d71512f509b18104602119304d3c449903821a0930fe0a30d440339d2c130239c08604702f0ae0c809023f07a41f0040010ef24156d0009140db4210aa2c94194841813eb41d3df3e747c4881f04154801f230a1fe12f2591ab26d13600c48811306500252d2e011a3871a44b50030040010009142c941918141d3df3e741544e45744644a4520742f500c0fa07b3e311e03212f29226303e0021a40e40b114c0030044b500094a41941d3df41544e45744a4520743011a400b48d0ba1d006b0000063e30083d01472f41cb46401100a00500e3990008de0083e13d914a1462e10072731d500018618217c18455b2731b734d20733f2ae0403a41561ef46201148b4b221c2b02e12332f400b40d3992f52b44c852000e00500a05b08400d42c24328f1041152ab09803d01f01010a0282681541e029801418c0002290db03b1832ae41d02104c0310170545112ed4402dd08f08147c02b06e0410224aa07a01807802a4ba32114e12636313d01300300400101010a0ab0f31e12690ef24105a1411541e029801418c17524342c28f2ab02826801f23036601d06913434a3c004a0c61432e121b2f42f50002290db03b1834072e145f06716932136214e0b63631c101311028001207c01010a05a1411e31aa1541e029801418c23036601d06913434a3c004a0c614338937100500d42c28f2ab02826801f2e10002290db03b1830092f552e3c700202104c0310170555110482ed4402dd08147c02b06e0410224aa07a01802a4ba32114e3630132b050601115a49a19d00b40d39921b0030040010ab0f31e12690ef24105a1411541e029824300a0054c800e52008411503d01010a00d05b42c28f2ab02826801f10409801418c23036601d06913434a3c004a0c61432e10002290db03b1833e20082f4464,
0x120c09905d00c0490504560150ec04814b02505500239d3c70030040194b50170220ab0f30310411e029804c06e1e126902102b0ef2411140da1e31aa00094a0db40b0a507440733943c3d13922bf21803003900091447b0aa5bb6ff5bf70370b5c77155d17174721f35b71f13721110240ad16520c05d16f00c12904905015245616a0150ec04814b3160250550cc00220739d0a21b73c749a47c00b21c4610520304f62ac41f00300401956d15400a00e00d01b01c4b54aa0010170220ab0f30310411e029804c06e1e126902102b0ef2411140da1e31aa21e2ef21b00001e1a914e3630132332231a42ae05a14102826801418c01010a01f0002290db03b2c93390a50081f23210242bc14b0e30b817f1db1060550b200209b04639d0de0613c70c306847c41f2bf14e34a3633c001304a2b02040bf4b213317c22320612b1572f81250400eb27e1033e14383a300b3fc32202d05b0d01041270c90871c30072734432743b300300401902826856d1542ae00a00e00d3401a401b01c0560294b54aa0010170220ab0f30310411e029804c06e1e126902102b0ef2411140da1e31aa21e2ef21b05a14101010a00001f01e1a901418c0002290db03b2c93390a500841922314e36301801302a2b021c07c1210520302ac41f11701c01b37e3b41f013a3b332102f01f01010a0ab0f30282681e31aa56d1541e029801418c38900500d3401a40002290db03b2c94840a71f00112e331f1d01c01e54092b432123324335406900001f01010a01418c02826801e1a905a1412ae00500d1a40a30a402f0002290db03b2c94840a741832100b3503a21721f10113532b439900a00500d2331a42ae05a14102826801418c01010a01f0002290db03b2c90a71ea1ee4183e60082b40c332104734a3c004a0bf17c1541e029801418c06401814e3630130002290db03b2c94840a74073e732116a0663160a90cc09320702a1b70ba49a00b33d04f09406b00001e1a956d1541e029800a00d08824335406904406401814e3630132331a42ae05a14102826801418c01010a01f0002290db03b2c90a71ea1ee4180081473530844611151270421c30072730201a107914f00e00d00018640b41742103b1822c917e18452e28a00333d0930cb4780373a33fc02d10514912a48a00b51719d1561cb15a0ab0f356d1541e029801418c00a00e1a404406401814e36301338300d0002290db03b2c90a71ea1ee4070081492b401115a4b219d23300b2b446140d5200841151270421c30072733990332b028007400000a00500e00d08824335406900091440b40f41742303b1822c93e24184062331570402230eb2f713310334c20443800b32221c28013d1261f03a31823fc3d702d05b0700d01042351270c90870e01d21c300727337e3b444327413a3b300001f01010a01418c02826805a1412ae00a00e00d3401a40002290db03b2c94845c80a44191f004f0402e13962a92511f73a82c618300e0008de3e13d900800332236314e01345c2b001f01010a01418c0282680002290db03b4840a41f203e18447447c3d11f039207813a02f07a39d01737200236835333d3363224b51f014e3630131a423036601d0a712800300400101f0ab0f356d1541e029801418c2ae0002290db03b2c93e31a447b02103102b0411e02980ef2410001be0db1bc1ba33906f4410a539d0480c751501500c0993f80f212e04c0622430fd5760930c60440270a40a304a01801a02f3c007a34a41f3210040191e12694b517e06046b0500490a80173720ab0f335333d56d00236833614e3630131a42ae00332223036601d0a71281541e029801418c1f000101f0002290db03b2c93e31f01f239209304407813a0a301802f07a07d05102251956d0004770aa3e34194844726fe3722df0075150f711a2db0000194374b50010009141822c907406f3002f81b33692df0070240f711a2db43724419a0b11fd22807b0c00760000194b50010009141822c93e341907444e07136824401519a0b11fd22807b0250c007600252e1e222e1903064ac00324100094a0db1f43e34197300741ba44e22a3383530931610440a33c401802f07a47d41f32800252e0161903064ac0541be30a28c44e0031a956d32223000094a0db,
0x10190014ee24310e00008c1692c71bc1ce3090091320000391f30ab0db13905845608b29b05000094a44140a1bc0711ba2fe1b71a611a04b15509715c0320151320000394574201bc0711ba17c1b315541731900094a40e4450740712fe1b91790070f741604b09714503201500024310e1320000394574201bc0711ba17c1b41801b315504b0970242db0321fd30b0c00040194b51db17f0b200094a4574200740711ba2fe44644e13f0324c630b03412403f10f0d63664273fc3163d723022f3a316a1824252d358a29629433333044f24f24d3b25703af3513ad27437c37b3243230044b513501237100500d21b1b90e64ee24310e00058e1d82971e12691201700ef2411480bd0ab0f30951311e31aa16d3a921205318c1541e02980161a903a00104535f36510a1bc1ce08c3621692c73090091320000391f30ab0db17d1394114e52c85b20af00003991513230908e00900003903f91410e2460f600003f0ab0e919320d29f00033833033232c3340aa1f30e121b45b48f0006082270d919b35742025519725f3783a437d2aa37943727300d09858630e58e2601e61501201d81481390951eb1ca1c71ea15507a2651661a22491c833e25033c39033b2f32f10d34f11a619320d2d03090fb2cb0020d94b500400300100900052336e2dc2a12a029f29e09f0e10e910e17913231531236742a4284493f33653de36413f0002280e10d319742025f19b3783593a432637d2aa37927309829130e2601e61bf1681201d81481393481000953be2671eb1ca1c71ea3bd1c815507a2651665861a247e33128137638321b1e938704e0080000030044b500130900909f19320d2d00fb2a129f2a029e2dc0000741f347a47106f40547347547647948148248c48e1bb1c806b4b019c3272e638119549841c4943b947520040019b42429542123e07a1e90123cc09f19320d2a129f2a029e2dc37100504e0001f306f0380aa47347547647948148248c48e1bb0091e911022158e1501201d81480951eb1ca1c715500009f0001f303847648248c48e1843cf0a71e906b4b019c00538319504e3273812e633124949849441c1a23b94593383eb33727c0005eb5ed5ef5f35fb1be1bc06f22b1a60110942a72a921123423230821b0051371772782e904e35c2641a631116e3941993912f20d936542842a3670044b500109f1323120002280e10710d927835c37d2730981a630e1e631116e1681d81393481002671ca1ea3bd1c807a1e95861501f63c90d93b81902de33e2503ec45a33c39045833b2f32f142e0d34f13de3653f340f44942845342942a36736e1795230e10e910e13f3150000044b500109f1323120002280e107122a0d92c933354a33044f24f20358c2d25882662d51e91c52650fb1320000e147107147347547947d48148548948c0aa3394055d203f0a51e91504ee00624300800000091403842203e15016835d4a11ff1202913263ed48a00b49a3db4444e837843743d3cc0072c90f908811b56f30c58625f3b43b13ac17910e13f0004b500109f3121971c513200a0000e107147348c0aa3394050a545340d4114158de41903f2c93873fd3e849c2641bf2d607a15509531200400109f1320000e107148e0aa3394233c915509507a1504ee0d900624308c08e00800009f0001f347148e0aa0384040d90110942a72a921123423230813717727800521b35c00d1b91a658e31116e0e61681201d81483481000952671eb1ca1c73bd1c815507a4ee0d924308c08e30900000900400109f0001f34711bc07147648248c48e0aa3390393b84710060101a41a918c10a0080000009143e31842c903e2290db3b600736b2f600000f0008de14614b1841801822c83b30eb0401031571a42e12d12f74b234c3e143800b3223a514a1fb0880a70693f60930303a41dc0d103804c06f07d05102906e01c01b00a00500e0f40ab0f31e12690ef24156d1541e029801418c0009143390711842ff3d059018244f3d92290db03e03b0a53a801115924831e43b0ce0f134f0003d014e3d93e10093a50112480db31e0f10c40d234f21c5200050008de3d03d93e13d53a405d0ad00c11104905002445600401900094a1bc4414450712f63001b21ba2f82fa2fe3a20242581110d10ad,
0x11ea01110b1d11af1f20f113c1120a624405d0960ac00094a07406f3002f86df1b22fc14e0094452501e02d70430530310003390dd22b0a75be44424f01110b1ae1590f125a0ce05b4c947706c24310e13204203d05c00003940640814e00940b40f2461631163f50e80e209206206c16c1e107e0a031704300705e04c1e01912e01c42d700c1840530310490503fb47b0a823405720e00000424308c3090090d61404b50fc0373a33bf13a02f23031806503203e20029c10e0025310260e70031ca0723c103420a03f18d0df0e62290e12dc29e2a12a01390011320d30000391f322b3000a745700820e40601703a0d30005b433922b5ba4402340dd17f20002456a0f408201911306520303203e00094a07444644e4521ba06f3002f84578df2000240e317f0dd20019d15a0111c84b23e100b4c805b47706c07e0431e02d705303140d5201d64814e339900e00500a01924329c10e06401814e1a72ec13018218b0fc0373a33bf13a02f23031811320303200253103f18d0260e70031ca0723c103420a0df0e62290e12dc29e2a12a013900113208d08a05f0d30000391f322b3000a759b6df00840b8de20e07b2923351fd00300094a07444e4521ba06f1b22fd20329219a14724400c3351b31960030044b500094a07444e4521ba06f3002f81b23e358a2004774b934b12f1d60fa24400c1110ca05d0960ac0002490044b500129c03204203d05c48108d08a05f52040d4e324310e13200a0000390744521ba06f30040640841041859b6df00840b8de4451d60ef04d1710210160003390dd22b5d00a74561eb07a01c0431e02d70530310960a507e3ab1ea51b0021ca38700300108c3090090df0e62291320e12dc29e2a12a01390d30000391f322b1bb1ca0ef04d07a1710214c701606504b0aa0e12dc29e2a12a00000aa1f30dd22b30106f4201ea0073b550542c07902006a0361ca0c13ed48a00b49a0122af0e41b213507a0a115f0b810c1a510618716d4513ca02509e0b207600024310e0451090260e710f11803f18d03420a0723c10df0e63872290e12dc29e2a12a013900113200a37100504e0d30000391f322b1bb0711ca0ef04d17102101609704b0aa0001f33390dd22b3010710a759a4201ca4710102fd0e61a918c10a0b500024310e1320d30000391f30db0e651b3ab0023a90e638710007a1ea1ca22905303a01600300108c3090091320e12dc29e2a12a013910a18c1a90d30000391f30db22b0e63ab07e05701c01b1320ab0f31e02980000391f30db4210a51ea53252f5035260161a903a10a05318c00094a3390db22b0741ba0a71000e80560bb07a27303c42c16922636223903b0452bd16d49d1351f501207c0e637138900538704e00000124310e1e12690ea1412291320e12dc29e2a12a01390200361ca0000391f30db22b0711bb0e63ab07e05701c45707a50309e15f1c81001e91d80950e64c321b0094ee24310e0001e029803a10a05e26806a0200361ca04e3872290e12dc29e2a12a01390011320000391f30db22b0711bb0080e60ed0d10bb38527346142c00b0793e100024310e13200a00e52004e00003944d6a917c0711bb3010083d53ea1e92bf05601c14e45707a36352f0260250a14b21e02981e12691bf0ea1411680161a91001dd05318c34805e2681201ca00a04e0950e64c321b0094ee24310e0001d83872290e12dc29e2a12a013900113203a10a0000391f30db22b0711bb0081473eb10008b05811d4e324310e13204e0000394410711bb3010083d41d808b05811d4e31c84b21c70c10a115f10c09702509e07600206504b00500a38704e53229a52f50352607a0290aa00300124310e0ef2410161a903a10a05318c2291320e12dc29e2a12a01390000391f30db22b4201ca01140d37400a0053990008de3da0081463d51c801115943a31f0ce3071e50d200028a14e3e23da3d00091c718a0df1691392c70f63090091320d30000390ab13920e0d300022d1b90d33930000e10d30242580a51110d10ad20c09905d00c46b1a615517913917d13501237121b0050bc16d1b900d3a94b50e658e2120951201d814805e05303a0450161311702971540bd35f1e30ef1e11e00ab3653621aa2411a926926829818c0f310a004,
0x147701a24b14e4b23af3ad5733631c837b3233400260e30a615519a53113f52d0c00044b50010161a90df20016800a26c03d04205c08d08a05f5204e324310e1320b219609e0d300003922b0a74201ba07407133700840b6df8de44644e2085114ba44c51e1390e600003922b0a73380710dd2000dd19617f2440242030320a61133ed03e06548a00b01649a01238b3710c30780680a206708000504702f0370660775114ba02c0f034a0722300343a303f16a16951e3d546f3c131820a3bf18d1ec18a0df1ca29c10e0191390e61684b50011320d300003922b0a74201ba30007406f1ea47b0163064ac1a900400113256d13900003922b1ba3381bc06f0db1ca06304b08001e0651681991eb0393ed48a00b49a0123710c30780680a206700504702f03706607700202c0f034a2303a316a1693e551e3d546f3183bf1ec18a0df4b51002290030011320e64f30d300003922b0a74201ba3391680ef17102901e0aa25f40807a1ea07001301d02d2fd1ca20a18d1400e70df0e60b51390d30000391f30e65332080794c84b200b1c852049a01211d1b213515f10c08b35d18716d09e0760020600174060580100571ff25f06a20037100e00500a1c938704e1ea2cc05404612903b09008615303c10e00300400108c3090091320e12dc29e2a12a013910916918a16a1ec3a33bf23031802d18d01d20a0130e70702fd1ca0b51400df0e60d30000391f30a71ea3ed48a00b49a0120c12af1b213515f10c0971a518716d09e07600206502104d0ef17104b01e0aa03b03c16918a12915316a1ec0460863a33bf05409023031809b0c834a46f00a37100504e0000721f33390dd2290a70741bb3013d04202004161910071842600490583fb0a806001740601005702025f0361ea00253100000324310e08c30900902d18d01d20a0130e70702fd0b514002701a14e1a70460863a33bf0540902303184b52cc03b03c16918a0e12dc29e2a12a01391090df0e61ca0040011320d30000391f30a71ba1ea0070a019116c00c0921842600490503fb0a801740636c0100571ea04b03206503e02104d0ef17101e0aa00024310e08c30900902d18d01d2fd0b520a4b50025310540902303180460863a33bf02701a14e1a70032cc03b03c16918a0e12dc29e2a12a01391090df0e61ca0040011320d30000391f30a71ba4201ea4352502461ea0130e707014020303203e00520029c10e04b06502104d0ef17101e2fd0b50aa00253102701a14e1a700309b0c834a46f0540902303180460863a33bf2cc03b03c16918a0e12dc29e2a12a01391090df0e61ca0040011320d30000391f30a71ba42040b1ea1dc24412e1c404c0621e13170280e83dc21c05b47706c4354814e31d624302d18d01d20a0130e70701401671c618218b20303203e20029c10e04b06502104d0ef17101e2fd0b50aa00253102701a14e1a700309b0c834a46f0540902303180460863a33bf2cc03b03c16918a0e12dc29e2a12a01391090df0e61ca00400113208d08a05f0d30000391f30a71ba42040b0081ea26551b25f13a0fc2ec0641ea02f03713001807a20e0025311ca4b503403f02622900300400108c3090091320e12dc29e2a12a01390e718d20a14e1a718218b3a33bf2303180df0e60d30000391f322b1ca0db26e0c40d20844d950500703d04225f05c05f00024310e13202003600003942140640841041840b25f4161910072601840493fb0a823405700024310e08c3090090fc0373a33bf13a02f2303180200361ea07a20e00253103420a03f18d0260e70031ca4b52290df0e60e12dc29e2a12a00040011321390d30000391f322b30040a26500c11a2e00040010500490009141bc1ba30058518126024b1490790842384d95050c900703d0423ab05c05f00024310e13206a02003600003942140841041800840b25f1e02d704105303147b4c74ed0001be3390dd22b1bc1ba06f0a520e26e2d12e00db0d200c0c45200490503fb0a82340570e217b09808724606c0cf07e24f25020e00520020303206503e1eb2ec06413001800424308c30900914e1a718218b0723c14b50aa29c1ea0025311ca03420a03f18d0260e70df0e60030012290e12dc29e2a12a013910e1320d30000391f322b4200a7,
0x14b500113204b1551ea1680d300003922b0a74201ba06f2081090450df2124ad0013090091320d300003922b3380751ea36623003402f13f0a303f0933fc0513a35190370731bc47d22802c0f415503804d0800630ef01e0160ab2411a90f30df2000021ea4b500300113256d1390e64f31680d300003922b0a74201ba3000741550113731d11af1f230713c0680391bc0373a33fc03f15500503804d08006301e1a94b50e64f30ef2410df2000021ea0030011321682080d300003922b0a74201ba3000748de15509347d00113256d1390e60b40cb00003922b3380711e85c01f01bc0781e502f1d02301ac2f636631c1550340243a213f26717f1db0b20b501924310e4c04ac56d13930601611326504d0800ef24139a0123710052081bc06301e1a90df2000021ea0031684b50010e64f33090091320d300003922b0a74201ba3000748de4461550113731d11af1f230713c0e30a60006df00914e6ce2ff26713f03403f3663fc2303a302f0370a30b409302c0f426707d05151907320856d1390ab0f301603804d08006301e1a94b50e64f30ef2410df2000021ea0030011321680d300003922b0a74201ba30007400820801502524602607b36307614e03401836602a2304b202f1c82500680300390930b40373a33fc03f26700a56d03804d0800ef24105107d51907320806301e1a94b50e64f30ab0f30df2000021ea0030011321681390d300003922b0a74201ba3000740088de2672a825e2e100b4b23220e30a612705b08313f3f50341630e236611606c2301010b902f0620430a309a06f09303026712c08501801a14e36302603302511a24715501521c0b256d4c01e02981e126901603826504d0800ef24105107d51907320806301e1a94b50e64f30ab0f30df2000021ea00300113216813900a0d300003922b0a74201ba3000740088de4462674b202a0391ac2662f60924010b524310e13200a16c0a000003936a1ba5d16df00840a6fe8de6ce17d1821805b63d526726c4310e204006c12522052712b34e00b14f0e30a600a00e52010b0942f609216c0a024310e1320000396df00840a8de6ce17d1821803d52ff2660cd21c08b2a504900c3a20044ac56d1393060df2000011321131db17f0b21961b309e0d300003922b0a71ba3383001bc0711e86df0081ee8de4461b221c20822803826504d08006301e1a94b50e64f30ef2410df2000021ea0030011321680d300003922b0a74201ba30007400840b2083c32443a23000390930cb0b40373a33fc03f4f809e3e026503209746d53a46c0040e64b54ac56d1393060011320161a90df2000380d300003922b0a71ba3383000740715d16de26547d0930392a527030000c2441b319600456d1390e64b500113203846c46d00003922b1ba3383000740715d16de1b258a2653f10b34132733290bb1010620fd09306f0430b947d4c90f002c00d08200000900124310e13256d1390e61e02981e12690df20003d05c0d300003922b0a73380713371e840b8df22809347d38d19a0242df1552461fd22807b0c007603436623002f2500cb0b40373a33fc03f20826c4e301924310e56d13901603804d08006301e1a94b50e64f30ef2410df2000021ea00300113216808d08a05f04203d05c1130d300003922b0a74201ba30007400840b6df8de2080401250eb27e12b10300b14f0941c80680780390930a456d1390e603800a00e5200b40cb0000395d10088de3d55c05c82500a206649a16a00b31638210f0d118719a25611f15e09324400c4f81fd2281470c007600456d1390e64b500113205e26800a0d300003922b0a71ba3000740710db1e80088de3d51ea1ec1b21b444e2460854774b201a24b1c814e0e30a63630243af3ad02631c37b32302515501521c0a40a31be02f0902303660342081b319617f1db09e0b201901603804d08006301e1a94b50e64f30ef2410df2000021ea00300116811300a26c03d04205c08d08a05f5204e324310e1320d300003922b0a74201ba30007400840b6df8de44620836302614e0550180ec02a4b20931c82700e30a600c3a20040e64ac56d1393060df20000113211300a1db17f0d300003922b0a71ba3383001bc0711e80086df8de3d56ce1b41b61ea1ee1b221c085,
0x100b14f0941c81492380880c900726c03d04208a08d05c05f00000124310e13916813200a00e52000003922b17c0db0710088de4724103eb3d540b2653620451690bc45f17d06701207c37138900502c22927821c2080e64ac56d13930605e2681e31aa0021ca0df20002003606a1554b51ea0032461680011320d300003922b0a71ba30021c46b31929b00094a0741ba2f72462583a20d120c09900c0490504560044b500094a0741ba44144544d0713001b22fe2f62291010620bb10d27346142c00b0793e133426521c52003022800024310e0ab0f31e12695111394ba00a00e02c2782080021ca0df20002003606a1554b50030011681321ea0d300003922b0a71ba30000821c26000745650542c0a60793342501be02f0902303660342290b414d0370863a33fc03f21c11300024310e4ac56d23c02c07d0302285111394ba0ab0f32782080021ca0df20002003606a1554b50030011681321ea0d300003922b0a71ba3000086df21c07b24607623c02c0510302285111394ba0ab0f32782080021ca0df20002003606a1554b50030011681321ea0d300003922b0a71ba3000081ea44e2290734e351921924310e13213902c0000394771f13370085ba2280070f711a24700024310e1320000391bc17c3001b32080073b550542c0793ed00b48a49a0123710c30780680a206728a1be14d0050470c802f0900370860660775114ba02c0f034a2303a316a16951e3d546f3183bf1ec18a00024310e1321390e60000390a76a917c3380dd20003046123404f52e01124f2a90522c632210d0621e131705e04c12e0ed1b22030bb0320a611327303e06542c1eb0790393ed00b39948a49a0123710c30780680a206700e00504702f03706607700202c0f034a0722300343a303f16a1693e551e3d546f3c131820a3bf18d1ec18a0df10000000300124310e0e606a0200361551681320d300003922b0a71ba3391ea0dd17f19602424429c10e01900113200003907444606f2f62fe1b22fc3001b21ea22900091403922b0751680df38b1a90160650023d20805114ba0931731741921ad16804b38700300113256d1390e61550d300003922b0a74200741553621690df03c10903b04516d1350121b200216800337100504e3870011320d300003922b0a71bb0746de3391684b20c11c80a115f0971d802509e01603a52f5031a910a0df1b20e600a04e0d300003922b0a71bb3016de3390710081b21eb0970390c13ed00b48a49a2af10c15f1b21a507609e18707203403f10f51e3d53c120a18d11800a38304e0001f222b0a71bb6de3390710080dd1b22343fb0304e325002f0372ea2303a31eb51e3183bf0df1a901201613506551d00130900924310e1320e637100504e0d300003922b0a71bb0746de33906f1684c90b90730435190520300f10c422610b13323901139e1d11af1f236113c12103907c04d3890802280055114ba02c2780320971e30ef0161e00ab1aa2411a92980f30df20000220804b1551ea16800300124310e1321390d300003922b0a74201ba1550932a527000c1b319609e03f3fc3a30371bc47d00456d1390e60df20023c4b51ea0011320d300003922b0a71ba3380711b21f027836623003402f07625007b03000c5191a60732783e030057d03946804d14d0805114ba1bc0370863a33fc03f2280044ac56d1390ab0f30ef24123c0320970161a90df20000220800304b1554b51ea0011321680d300003922b0a74201ba0088de22830312c02603336300703414e1f336601835623008302a25402f4b226c2501c803d04208a08d4e305c05f00024310e4ac56d30600a06803904d0805111394ba0ef2411bc0373a33fc03f22823c0320970161a90df20004b1554b50022080030011321ea1680d300003922b0a74201ba0088de40b27800c36f3d131d00400113256d1390000391ba3381bc1b21e923c01146538a3e10c332f00b0470ae4c807834a22f05b40d5200933c04274c906c4e30a40721240a505802f1a523c0ad08b2302a527031d13611e0ca04936600c0341b319630b09e00424310e0e64b51ea4ac56d1393060df20000113200a00500e3990d300003922b0a71ba3383010711b20088de44622838b0805114ba51e0160df0651ca1390e6,
0x131820a3bf18d1ec0e718a00000324310e0e606a02003615538716800113200a37100504e1bc00003922b0a73390dd1ca01500c0251790263ab36307314e51901803002a0c40ce0db15901124811f0d10ed0bb27342c22631e43b23934f39e10d3612961215114ba27817d01207c3713891bc00522829a16421c0021e31e105e1e00ab1ca3061aa2692682980f30df2001ea00030900900300424310e1394b500106a0200361551681320d300003922b0a71ba1bc0b904306c05228e0f136b24824342c10e1320000390a747b8de0091f13371462c814b24809306f0510435190b907306c05f05b0840f10c410b1330111d11af1f213c0791ac4e451f04401801a14e36302602501527847d0b524310e56d1390e64c00ab0f31e02981e12690021ca0df20002003606a1554b51ea00300116807c38917d0123710051bc22816421c3090091320d300003922b0a71ba1f02780930fd09a06210122804401814e3630260250bb01527327847d42c0f00be02c00d08200024310e56d1390e60ab0f31e02981e12690021ca0df20002003606a1554b51ea0030011681320d300003922b0a71ba8df2281bd4865194a516105109352556d1390e60e501a0440180000390a733847747b4831f03343d11ee47233622802502601536300c14e0491a601808b25602a05829729110d0302962285114ba1bc0044ac56d1390ab0f31e02981e126929a21c0021ca4b500305e2683060df20006a1ea0010200361551681320d300003922b0a71ba0088de1bc2730980bb0cf0ed0a50d10ad09905d00024310e13200003917c44544d0713011b529a28e09808706c0cf0b90430523a44b224310e1323e100b46152000e00a0000390a747b0088de1f13373d53e13d029742c1272731160bb10106250100024310e1320000390a717c4831f13375c629636314e02601802502a0153a400c10d11f0620d11010ed0520ca05d0bb0430ad2730b90a503d3ab05c00000424310e3061e029805e2681e12690021ca0df20002003606a1554b500300116813221c5111ea1394ba0d300003922b0a71ba8de1f13d540b2913221de20106204309a06f09326529147922d1ac00b0a60793e11bc0440e501801a14e36302602501527847d0b524310e56d1390e64c00ab0f31e02981e12690021ca0df20002003606a4b51ea0030011ff21c15516813200a0d300003922b0a71ba0088de1f01bc0620fd1de09346129552056d1390e600e0000390a733847b4838de1f01ee6fa1e80033353363d52912730980bb0cf1010b906204309a06f0930515190732914e31bc00024310e56d1390ab0f31e02981e126947d0e604401814e3630260250152780021ca4b50030010df2001ea02003606a1551681320d300003922b0a71ba0088de1f03eb1bc2900881280073b34f54151da4b616f07210f3c031634a16a1030c81530eb25d3470403505371571cc1721f100b2e13224b22011de22b06204352509a06f0932650004f31d94ac56d1391e02981e126900a00e0e501a01010a0b10c00343662302914e31bc24310e04401814e36302602501527847d0e60ab0f34f40021ca0df20002003606a1554b51ea00300116813221c0d300003922b0a71ba0088de1f03eb33629119322c1bd5194a64a50510000aa33847732c3d43361ed2652730980bb0cf1010b906204309a06f0930515190732961840b10c003436623029126500024310e56d1394f40ab0f31e02981e126947d0e60b80b203f3fc3a30371bc04401814e3630260250152780021ca0df20002003606a1554b51ea00300116813221c0d300003922b0a71ba0088de1f03eb3d51bc1492383b51d40074f520627f04039648c15621100b4b60111c84610724b21de3c048619334a1bd0470625194a64a50fe0fd16105109329500024310e0e64f34ac00156d1390ab0f31e02981e126900500e3990e501a04401852040d00a01010a0df20002003606a1551681320d300003922b0a73380088de1f01ee4724103eb3d540a17e3362963a41de20122b06204352509a06f0e50000aa0a733847b4838de6fa3d53361eb2950732095191610510930a302f09056d1390e600003936e0a73384771f01ee1e840a4842913663360343682901281030eb04012522012b,
0x110e0d614003f18d03420a0723c151120e00245100307a1554b51680040011321394ba1d800003922b1ba0dd8de0083001b221c31705e1e10f206e11f10100c0bb31027300726c03d04208a08d05c05f00021c0dd1b314424310e1b22030723c103420a03f18d24651120e00245100307a1554b51680040011321394ba1d800003922b1ba0dd8de0083001b240b22825b3bc2662190cd06003a1a80ab21c0a644d38b0800361751d302003300245107a1551390030011681320e300003922b0dd8de0081f13372ff6ce17d21c3f508a08d21c05f03007301b0224b500245107a1550030011681321d31750333ad3233af37b3b227401e38b08013903602000003922b0dd8de0081f13373da17d3eb47721c00c1b31960001be1bc1ba1b81b258a1b32e85382c04b224b1c81320e600a5200000391bc0dd06f8de0081f13371801824084104184202283eb6ff3d52c93da21c1a80ab03a02206007305825f1be14d2be08f0611880a30b413809322821c0480c72080151e90200360801d803802902b0ef1710161bc56d0e64b50260e718218b3a33bf23031800245107a15513900300116813200003922b1ba0dd8de0081f01d83ab0a505809606005303a2d71a81e00ab01c01b09107d00245107a15513900300116813200003922b0dd4213011ef22827303d0bb05c0ed05812e06005e03a3171a81e10ab05601b0fd05100024310e00245107a15513900300116813200003922b0dd17c3011ed21c05e3171c41e100c0562a409a0931ca1c756d0e614424310e0d614020e0024510034b51680040011320380290ef1710161bc07a15513900003922b1ba0dd1f01b21e92a82e125e4b200b08332212c12705b0333f51632730e20981160bb06c0cf0ed0a512e09605e0533172d71e125c1e005606101c09a0b406f09321c1e90480c70151d822d40219900024310e56d0e60260e73a33bf20e0024510034b516800400113200a13b02b0380290ef1710161bc07a15513900003922b1ba0dd8de0081f03361d846501105b40d5204c906c4e30a505809606005303a38a2d71a825d2892c11e00ab0de08f18901c01b0c20a40d409107d24310e22f24023031834a46f00245107a15513900300116813200a00539900003922b0dd8de0083013353eb1ef21c4b21c83294e30ed05812e06005e03a3171a81e125c0ab05606101b0fd0cb05124310e3a33bf00245107a15513900300116813200a00003922b0dd8de0083013353eb4061ed1e94d700c0935071ca1c756d14424310e19940213b02b0380290ef1710161bc0e620e00245100307a1551394b516800400113200003922b1ba0dd1f03361b21d800c05d0500ac38005303a2d71a81e00ab01c01b09107d0044b503f18d03420a00245100300094a22b0740a51ba0dd1b81b21ef1ca05e3171c41e100c0562a409a0931c71bc23c03203e56d0e614424310e0d614020e00245100307a1551394b516800400113200003922b1ba0dd1f04571bc00c0501c438005e03a3171a81e10ab05601b0fd0510030044b50d614003f18d03420a00094a22b0740a51ba0dd1b81b21ed1c753205303a2d71a81e00ab01c01b09107d0260e703f18d03420a00094a22b0740a51ba0dd4571ef1bc00c05031038000703a03d04233a05c24a23c23b20819951406300056d0e64f324614424310e03f18d03420a20e00245100307a1551394b516800400113200003922b1ba0dd1f030033619940222d13b30002b3131b20ef19923c20326252201e36903617502003324603f18d03420a0723c120e00429c00245107a1550035140634b51680014f30e613910e13200003922b1ba0dd1f030033617d1991ea0163d23064ac1a95114ba0df0932001731741921ad1c73871bc02006a03615500156d1390e61681320d300003922b0a71554b21c81e91d81c70a110c15f02507609e1ea51001605e05303a52652f5031a926818c10a0df1ca06a02003615538716800113200a00504e1bc0d300003922b0a73391c70583ab0603a90020030011320000390744213014414454570701ea3b50070e45050b81063ca0b200203e42c1eb0790390c13ed48a00b49a0120c30780680a206704702f03706607734a0722300343a303f16a02616951e3d546f3c1,
0x10932d70a40a31e008f0410540312920ac1361470ca00300156d23031834a46f0df19903802906502102b52040d00a00d5140e613910e2fd0e20b51320d30000390a51f033907406f48d0083d53d02ff6d71b91bc20002006a0361685111550393ed00b01248a37149a0050c30780680a20674ba02c0f004702f03706607751e45c07a1390e616918a14e1a718218b16a1ec3a33bf23031834a46f0df1992fd0e20b50d30000391ba3000a41550ef17104d01e0800df1992fd0e20b50d30000390a75d03374201682480320a603e06502104d0ef52206a07936c1550022cc09b05404603b3e510e00300400112230900913203c0860900c80393ed00b0f001237100545c18218b14e1a70c304734a46f48a49a0a206616a1ec0680373a33bf07802f23031806707716918a02c51e07a1390e60df1992fd0e20b50d30000391ba3000a43391550650210a604d2480ef36917126c01e03d04208a08d25f05c05f2430130e707014002d18d01d20a0393ed00b0f001237100545c18218b14e1a70c304748a49a0a206616a1ec06803707802f06707702c51e0e60460863a33bf05409023031809b0c834a46f29c0020033e52cc03b03c07a13916918a0df1991222fd0b53090090e200400110e1320d30000391ba3000a433940b1553c70583c83c602a3a405203001c01b0ea01605e1e00530ab03a19941f2ac1411a926829818c0f310a0df1bc1ea38704e0e207a15516800113256d1390e60d300003922b0e25113704ba0931731741921ad56d0e607a1551393870e216800113200003922b3381ea1e02d70410530311ea04b0654c74ed3870e200245107a15513900300116813200003922b0dd3391bc00c11f05d0d10ad0ed1790a532947721c0150ec3040250553c80635111bc19902a3a405200203002b04101c52e01b0224ba02c0ef01605e1e00530ab03a41f2ac2411a926829818c0f310a0df0e200300424310e56d0e64f34b516800113207a1551390d300003922b1ba0e223036608f03405425007606107b3a300c3fc04903f04608b38f1a605824900402907c38900538c3f41211171e31aa3090090190634b54f30ec0550150253c85111bc02b0ef2410410224ba02a3a403001b0ab0f32ac05201c1e029802c41f56d0e607a15513919900252e05318c03a10a0161a90df0e20030011681320d300003922b1ba40a21c26c08a08d24310e1320000398de0081801822c86931d83ab0b90730801320000396ff7037153371bc47101000024310e13210a18c1a90000390db22919918e0350070e217b0871d902006c0cf06a0362282b640203813b02902b0ef1710161991bc42c0be02c00d1d820e00245100000900300424310e0e64b516800113207a15513900003922b1ba0dd0e218e0350072260e217b0980871d902023906c0cf06a0362bd2282b624b2930ea47f1e31171215114ba21c07c1d838900500000924310e20e00245100307a1551394b516800400113200003922b1ba0dd8de1d808038b03601602003e20803224803f18d03420a0723c151120e4b50044ba3462930ea47f1e311712121c00245107a15513900300116813207c1d838900500003922b1ba0dd8de30024b1b22032460011320000390741ba44644e45206f2fe3001b224801110b1d11af1f20f113c05b07906c06a2280801ac4021e917d16419903813b02902b0ef1710161bc0b530900924310e0e64c020e00245100307a1551394b51680040011320121d837100500003922b1ba0dd8de1f021c0930d40a91381891521882c134739b2c51e42312e22712a60111d11af1f213c22d56d1390e618218b16a1ec22f2400000390a50dd14e0091f07151e83351e90360200802081994b51680011321e902b0ef1710161bc07a15513900003922b1ba0dd1f03001991a80ab03a0220600730583ab2282b621c5114ba1d820e00245100307a1551394b516800400113200003922b1ba0dd8de0081d82d71e00530410960b90a500022b0a50dd06f33730140e22808038b03601602003e20803221c51120e00245100307a1554b51680040011321394ba1d800003922b1ba0dd8de00830021c06e1011e10bb31727305e1911c400c05038003a1a80ab02207322821c0dd1b31b2203000246144243,
0x10dd0e31c84b21e940223d08013b0a61ea06502b24823c1e20ef36952203d08425f05c05f56d0130e707014002d18d01d20a15500a00500d5140e613940746f4b529c0025313493bf22e1a728c3180032cc1df1901bc18a0df1991222fd0b53090090e200400110e1320d30000391ba3001f040b1e943320820f2620d702102b0ef52225f21736a1bc0040010130e707014002d18d01d20a0df1991555140e613910e2fd0e20b51320d30000391ba3001f03391bc2382664b20120ec17d20c05502750f08121a04421c20807902006a0365220ef2580170220ab1a801024b0bc0021bc21f4b500300114e1a70df19915500a37100500d5140e613910e2fd0e20b51320d30000391ba3001f03390741bc0244d04cf00719120c00c2600491a645600000401924310e2462084b50011320000391ba3002c907407140a44117c2fe20c25e2a800b2e13221120ad1dc0310d104104c1e006e2d71e11490143172380cf0280c90870bb00727319109905d00c26004905008b0cd00000400124310e13202d18d0df1992fd0e20b515500a00d2080d30000391ba3002c93391bc07144117c0081463d42ff23812829019d13400b00712a1d451723815615a1490111c840d18400024310e13202d18d01d20a0df1992fd0e20b500a00500e39900d0d30000392c940a17c28a0081463d52661c80cd0e308b2591ab0491b31db09e0b20044b500094a1ba3008de0740714411b200814644625a25e2a800b2e132212705b11606c4b20280e32670140a63170b22d70241e10461e009731c2df36d05606101c03223b09a0b406f23d21c24a1ea03802102902b01956d3a33bf0df19915500a00500d5140e613910e2fd0e20b54b52460021bc00300113224b0d30000391ba3001f033907448d2580c005419a08f19d25000b06112a0465170b215615a0e30111c840d3994b20120a617d02431c2df36d09720803221c23d1ea03802102902b0ef52052208425f05f0190130e707014002d18d3a33bf01d20a23031815500a00e37100500d5140e613910e4b52460bc0021bc00321f0df1992fd0b50e20011320d30000391ba3001f033907440b24b30b05404608f0610a30b409324b21c00400113256d1390e63a33bf2303180df1992fd0e20b50d30000391ba0a51f03391bc0711e81b221c00c0fa07b1a50762b509b0540de08f0c20a400400113224023031834a46f0df1992fd0e20b50d30000391ba0a53391bc0711b21ef24b1b309e2b50460de0610fe0cb0040011322403a33bf34a46f0df1992fd0e20b50d30000391ba0a53391bc0711b21ed21c19100700c1842600490503fb0a80170220ab1a820801002025f0365220ef1bc0000042430130e707014002d18d01d20a0df1991555140e613910e2fd0e20b54b50011320d30000391ba3001f033907406f1bc0111ae31b25a1e70ce01203d0421bc05c21c23d1ea0380290130e70701400df19915537100500d5140e613910e2fd0e20b51320d30000391ba3001f033907406f48d1bc3fb01709202216c0ab0a01a823b01024a00156d0df1995140e613910e2fd0e20b51320d30000390a51f033907406f1e840a21c09332b32a2eb56d1390e60000391f01e85b71ea05b3a406c3dc0140282d73171e01e104106e03104c0ac12e05d2582440241bc1d60190df19924600129c03203e02102b1554e300d5140e61392fd0e20b524310e1320d30000391ba3001f033907406f48d00840b3d01bc4b21bc0a600a00d5140e613910e2fd0e20b513206502102b1550d30000391ba3001f033907406f48d00840b3d02ff1bc00c11f1c40f204c06e1e13170283dc3a405b06c0142d71e004103109657b1ab1115340030040df1992fd0e20b54b50014e300d24310e1320d30000391ba0a52c933907406f1b200840b3d02fd1d625705b35a06c27701400c1d62d707b09b1e02920de01c0540c209108f0932500cb0b40610460dd1b31bc19a0e300300456d0130e707014002d18d3a33bf01d20a23031834a46f0df1994b500103802906503203e02102b1551c819d00b12a51715652000e15a01100540d4e324300a39900d5140e613910e2fd0e20b51320d30000391ba3001f033907406f48d00840b3d01462ff1bc12f4b909b05b0de06c0fe014,
0x12c90bb3e133400b25046108f1270541160761bc07b09906100c04601538f02502708121852109406b26614e1a73a33bf23031816430900900a00e24900452000d1a64b52560a016c09203001b0bb04908b0020600030011320cf0581550170220ab1a801012c0df1992fd0e20b51840d30000391ba3392c900811607819d08f00b05412a13f51704615615a0610110684b21d608312c0330071f335600230025406503902102902b0ef39940d52052204b1e703d04208425f05c05f00000300124310e1320130e707014002d18d3a33bf01d20a2303180df1992fd0e20b515518400a00500e00d0bb0cf0d30000391ba3392c940b12c24526f21700400113214b2550130e72853430701401652fe0cc1181803451550711190df1992fd0e20b50d30000391ba3392c90750cf1e02d70410140310cf29a09857f2733f90bb1bc09900c01504905002508b0020600270170810220440ab24a1a823b01005802025f0361b24b500000300400124310e13256d1390130e714e1a707014002d18d01d20a0df1992fd0e20b51551840d30000391ba3392c91f00740bb06e1e104c3170d10280ed0df1992fd0e20b50d30000393013390a50715904161bc03209721c00206503802102902b0ef52204b0032fd0e20b51551844b50011320d30000391ba3392c91f00744201b205f1d83b536c42c17d3ed00b01248a00237149a2cc0050c30780680a203b06702c0f03e504702f03706603c07751e45c07a10e0030040011390e612230900913216918a14e1a718218b16a1ec3a33bf23031804a3c134a46f0df1992fd0e20b51550d30000391ba3390a418404d0210ef06552204b06a07903951e0e60df1992fd0e20b50d30000393013390a706f3ea2c917d43218408025f1b251117d4ba1bc15510e1321390130e707014002d18d01d20a0df1992fd0e20b50d30000391ba3001550ab0221a80730100df1992fd0e20b50d30000390a533740a1b202b0ef0805222fd0e20b50d30000390a53372c942018443320820f2620d702102b0ef52225f21736a37517d0040011320130e707014002d18d01d20a0df1992fd0e20b51550d30000391ba30033917d0550270ec08121852109406b26601217d20c0a016c09252003001701b0220ab1a83c20101b20bc00218421f10e00300113214e1a70df1992fd0e20b515537100502c1bc0d30000391ba30033907417d0121d82721b203d04205c05f10e1322fd0e20b537100502c1bc0d30000391ba30033907440b1b20e30b202404631c2df36d0611b20681d61e708312c0330071f335625408400001924310e3a33bf02c4b524600218400300113205f04203d05c0390290ef17101e25f07014001d20a02d18d0130e70df1992fd0e20b51551bc0d30000391ba30033907440b2c91b226e31b1e70121320e60130e70701400df1992fd0e20b537100504203d0d30000390a58de54f2c90091e71c84b200a0008de3eb3d53d03da0081d62591ab0e31db1b30b209e0460610680043a33bf0df1992fd0e20b51551bc4b50021840030011320d30000391ba3003390741b23db1b20071910a000c51516c26004905017e0921840a806003001701b0220ab1a836c0101b229c00000401924310e02d18d01d20a0df1992fd0e20b51551bc4b52460011320d30000391ba30033907406f1840121d82721b203d04205c05f10e1322fd0e20b537100502c1bc0d30000391ba30033907406f40b1b226e31b1e70121b21320e60130e70701400df1992fd0e20b515537100502c1bc04203d05c0d30000391ba30033907406f40b2c91b229205414708f1b319a0780dd19d0e300b1b212a04651706115615a0680111c81d640d4b23990030043a33bf23031800a00500e4b524600103203e02102b52008405f02c08312c0330071f33562540390290ef17101e1551bc25f07014001d20a02d18d03d04205c24310e0001320130e70df1992fd0e20b50d30000391ba30033907406f40b2c90081b20070a019116c00c51509218426004905017e3fb0a80603051a80101e929c2464b50022cc53122e1df34928c1901bc51400000300401900124310e1390e612230900913218a1a73bf31802d18d01d20a0df1992fd0e20b50d30000391ba3001f01bc5f250d1b3,
0x11e02980bd0ab0f31b90d30009142280db6ff5bb5bf7035c770b7155d17171f322a0e207e01c1041e00872d733d05b0594183222b80bb2730201a10aa2dd0290060ef42f17100b1fa1b622235b07f07925249a2f91f91f84b204f0942810892b70b01b53f207548f3dd2fd0b520a1191181400e700a0080000094374b502e00f00d0360d30001ba3392c930022807440b0a50dd0cf0560e81e11c33171270ff35b4b23f20750e748f00a00d0002c90a50dd22703b55a3e00bb00245120e0030044b502e0001ba3390740a50dd22b0b506306408501801a07a3a01540c53ae00642f2fa14e08325208a08d2822b83630d52810920590ff1b43dd5572fd0701e026829818c0df06a0080000094374b502e00f00d0360d31b90001ba3392c93002280741f00a406a0b91541ce0f61dd07a05310002e18c1e02980001ba3390740a40db22b07000642f41a2fa25208a08d2542b828109207f0ff3dd5572fd00800000900f00d2681a90360d31b90002c92281840db42022a06c1660450ee4221ce2c70f607a06a2dd00605c16918a1090080004374b502e00f00d0360003392c93000741f00a40dd06a4ff27b13a05f04702f51e23031834a46f0001861841f00dd03b1820a706a06401851e14e1a70001f00dd4070a705f0fb07751e07a08e0e916918a0009141f00a40dd03f05c20002006a0361680393ed48a00b49a0120c30780680a206704702f03706607745c07a3705114ba0931731741921ad05c38706c37100500a04e0bb34a2303a316a18214e16946f3183bf1ec18b1a718a0df1992fd0e20e656d1390011320b50d300003903600209736c0c104b05f4b20361d82f60200120072723b55052d442c05c1c900000324310e02d18d01d20a04a3c10df1992fd0e20b500a37100504e38706c0bb0011320d300003933905c52109406b2660121350a016d16c00209252006003001701b02207a0cf2180700ab1a801005805c00313937100504e21f38706c0011c90bb0df1992fd0b51320e20d30000393392c905c04d0210ef09752204b06a00207917d0390c13ed48a00b49a0120c30780680a206704702f03706607700316918a16a1ec3a33bf23031834a46f00a37100504e38706c0011c90bb0df1992fd0b51320e20700d30000393392c90a70cf0ef52202906a03807924a4b223b2660a016c01209252013511d16d08b00206001702207a51e00356d1390e600a37100504e21f1c905838706c0bb0011320ab1a801005c0df1992fd0e20b50d30000393392c91f007009702100204d17d0c12501d601206806702f03707751e07a05c0ef52204b08425f05f0031390e616918a0130e707014002d18d3a33bf01d20a23031837100504e38706c0011c90bb0df1992fd0b51320e20d30000393392c940b05c07605410c08f19d25000b06112a04651709e15615a15f0111d64b20c109700206502140d39902902b1e70033a33bf23031800a00500e1c905c04b38706c00113252008405f04e0bb0ef52225f07014001d20a02d18d0130e70df1992fd0e20b50d30000393392c940b0a505c1710ef01e0290360390201370070d73b55052d451442c06c07a03c03b2b321200000130900924310e1321390e616918a02d18d01d20a04a3c10df1992fd0e20b50bb0d300003907506c0930910fd09a01c0561e01e12d731701402806c3dc05b4614c800b0393e11370d702102902b0ef5205224e325f21724310e56d0e60130e707014002d18d01d20a00a00e04e15804408102709c1951c90bb07a03c03b2b321230900900113216918a13914e1a70df1992fd0e20b50d30000390752c906c1e217106501e04b25f0cf0022cc53122e1df34928c1900bb15500300400112230900913218a1a73bf3180130e707014002d18d01d20a0df1992fd0e20b50d30000391ba0bb3051a80600100581550025313493bf28c31822e1a70032cc1df1900bb18a0df1991222fd0b53090090e20040011320d30000391ba40a0cf3c206505f04b1d803601237102027200500702c3b55052d451437542c0bb00024310e1321390e602d18d01d20a04a3c10df1992fd0e20b51550d30000391ba3390bb47f05a1e323911722612107c1160bb0cf38900500d0df1992fd0e20b51840d30000391ba339,
0x10db25e20400014e14c1463d43da0051390064f708e07102d0130b611918d0e71090080000360009142291840dd13735c0d709d02101702b0220ef0ab2410f30df13212c03b06d35524936a06a00402e00a00f00d0d30001ba3392c930022806a35b4b22ce3f207548f3dd2fd0450e71090360d300033900622807543b0a50dd13200b4724c849f52005948f5572fd04536232c16903c07a0f612c18c0df0cf00a00e00d1b90d30002c922818443b6f90a412c0951501310e907a11600f00d1e31aa0df0cf0360d30002c922818443b6f90a41f312c0c500606442f01817b08a08d14e0832522820923630d52810595571b43dd2fd04536216903c00800000900f00d18c0361b90d30002c922818443b6f90db1f30a711607a03c42216904518a10900043b6f90a40dd0cf00642f17b19f08a08d2522820922810595573dd2fd07018c0df12c06a1160cf4374b502e00800000900f00d0361b90d30001ba3392c930022807406a3864844824800631324a93ed42f48a00b1fa1b622249a2f91f91f80120c307832f0680a219812c06717a0470c802f0ae03708606615313001a07712607a45c0f613534a23022f3a316a18214e16946f3182403bf1ec18b1a718a00a37100500000f00d0360002c93002281bc1840a41f10dd12c0064f708e1d70fc0640fb0ae03701807707a4302dc00800016918a14e1a73a33bf22f2400360009141840a41f10dd1f313506305707301b0223a10ab0f30df0e64374b502e00f00d0cf0d30001ba3392c93002280740a51160b70921a819f0ab00601b42f0571fa1b622235b2522f91f91f84b22812b70b01b53f207548f3dd2fd0b51191181400e700a00800000900f00d0360d30001ba3392c922807418440a0a50dd0e60c53920063c842f1d908302a17b08a08d2543a428209203910d05203002905601c01b0ef1e11e00ab2412692980f30df0cf1160e60080004374b502e00f00d0360d30001ba3392c930022807440b0cf07a0180bd14e02a2193630d55571b42fd0ab0700f30df1164374b502e00f00d0e61b90d30001ba3392c930022807440b0a41163864844824800631324a912c3ed42f1fa48a00b1b62222f949a1f91f80120c307832f0680a219806717a0470c802f0ae03708606615313001a07712607a45c0f611634a23022f3a316a18214e16946f3182403bf1ec18b1a718a00a37100500000f00d0360002c93002281bc18440b1f10a40dd11638628a14d28803600091470070471003e3ea4213371320630853a00009143002281bc7301f26fa40712c3861d64a901208e27b0680fc2ee02a0640670fb04703706601807707a0304301482dc00f37100516918a14e1a716a1ec3a33bf34a46f0360008de40b1f10a40dd1f31160111d00f81591e54090ce1161220e60e22dd00621e0aa0e807e00209356d39d03806f0bd07d0510170da02902b06e05604101c01b0221e30ef1e11e00ab1aa2412692980f30df0cf06a0030040050080004374b502e00f00d0360d30001ba3392c930022807440b1f00e632212705b1c31041d508733d00b0ba04f09406b11600a0e80561e12692dd00621e07e0000aa0081220930380290ef24105107d06f01c1e029856d0bd01b0ab0f30df0cf06a4374b502e00f00d0d30360001ba3392c930022807440b1f00081163c83920642b002e0e80561e126900621e07e01c1e02980000aa0290ef2410080d303600033991422807418440b0a50db1f33d112225e2a800b2e13221dc1121490d10ad10509905d0fc00c0610490503a308b3fc0cd03f04622925a0150253c806407403300711604211508410e00a24603104c0e60e20da1e31aa02b06e0561e12690412dd00621e07e0000aa43700800f00d00239d0170224b500400302e0930380290ef24105107d06f01c1e029856d0bd01b0ab0f30df0cf06a0d30360001ba3392c930022807440b1f00081461163a33fc06103f0460fc25a0d00f70c900f00239d0170220ab0f34b500400302e0001ba3398de3000740a50db1f303b22b00814617f11612a00b51719d15615a01140d52000a00500e3990008de3e20081463d510e23036644e0343680a712800f00d0002c90740db0aa1f307103b18222b3e30e614e2bf3630d507f5571b42fd1a9,
0x12c003f0dd11b0df07018a35f16908c2c70f607a11b16623a16447e00600806a2494b500402e32000028138300900f00d0d30360001ba3392c92280741840a400803e08c31347b2620310150430c709101700249f32505506402747201801a00b14e4c85201ff36305955706c1b42fd1e007029818c0df15b0480c508311b00300400a00e00f00d06a4b502e1b90d30001ba3392c92280741840a400803b0a711b13505f3d50000009141840a403b0a73d10dd15b0d51b42fd0700df11b0d30001ba3392c92280741840a400803b0a73d011b00c0fa07b11e12f2922630e40b114c0c60691c214313411b0071451360201a103204b03e06513f0790393ed00b48a49a0c30780680a205f09b0541810460470c802f09023f03708606600234a23022f3a316a3e546f3182403bf1ec00300400a00000f06a4b502e38300d0001ba3392c922807418400803b0a73d00dd11b1471b32920dd0b10b80690d00880c90030044b50001ba94a30107403b06f44644e1b217f1451361b312f0dd0e40b80c60d015b1d40001ba1be3011bc03b06f4464521b218113617107f0ef2fd04d1eb0210d30003392280a70dd3ea5d045613f4f71d70fc05f51e0373a33bf0ae22f24000018618403b0a70dd1f005f43320f00c14515d15c00709c04202711501a08414e14b3630120130881102330691c101d0b63664472305551f02ae0d807a3b60063e815421e05a01e0281e00140104aa1411a926829818c10a0df13706d35524936a13f06a00402e37100500800000f00d0360d30001ba3392c930006a02739227612614e13d36341f1d201312116528007c16811707a13f2dd56d3b600615421e1e305a01e0281e00140101aa1411a926829818c10a0df1374374b502e38900500800000f00d06a0360d30001ba3392c930007413f3a81120760ad07b09905d00c04905008b0cd10e4b20791a10200071d322913d01512602539202727614e36301308823306922332100a24602826805a1413b62dd00621e01010a00001e1a900803104104c06e1e126900239d0170220ab0f307a13f15401418c1e02980df13743706a00f00d4b500400302e0d30360001ba3392c93000740081683c004a34a0bf04717c0c32b40a40a338d13f15a16508806901d3662301f00282683b62dd00621e01418c01010a00001e1a90df13706a4374b502e00800f00d0360d30001ba3392c93000740a713f0070200421a111507908413c0c41f20db01131f1d01e540900500000f00d0002c918440b41742103b3e218217e0091651030eb00b04028d1571cc1720f80113df14b33239900a00500e3b621e01418c01010a00001e1a90df13700f00d0d30002c92291841820a73d100815a3530c20b404703734a3a33c03fc04a02d0bf10517c14920612b2f81250400eb27e10300b33d09410e52000a00e0282683b608806901d3662301f000621e01418c01010a00001e1a90df13700800f00d0360d30002c92291841820a70083d514b0111d00f81591e54090ce13f0050282683b62dd00621e01418c01010a00001e1a90df13706a4374b502e00800f00d0360d30001ba3392c93000740a71f03d013f01525a02500213f4651cb3ed00b15517c0bf04a3c034a0310170470435190c209107d0930cb0b40460370863a33fc02d10514914b10e4b239900300a0050ab0f356d1541e029802701a04406401814e3630130791a10200071d313d12623305a1413b602826808806901d3662301f02dd00621e01418c01010a00000801e1a90df1374374b502e00f00d06a0d30360001ba3392c93000740a71f03d000813f0111f10db35020400014e14c1463d43e600515516e3ba2291360fa1fe0151a510602500213f04c03106204309a06f0930c20fe09b0470c834a1833c025104a0400bf1571cc3ef17c0114103ed48a00b13900300400500e2461e126956d1541e029802701a04406401814e36301338339910e4b20791a10200071d313d12623305a14102826808806901d3662301f02dd00600800a3b621e01418c01010a00001e1a90df1374374b502e06a00f00d0d30360001ba3392c93000740a71f03d00083da14b24411211105d0960ac36929c2dd00600800f00d03600094a2c930007403e3d844506f13f0112a8,
0x109a04c0930f207d11f51900c0170ca05d47b0ac03104309138d4503133602622020155800c700205502706404401a01814e36304801323346a01d3662301f00030044b502e0ab0f30282681e126905a1411ff06a3b656d1541e02982ae00621e01418c01e1a900001010a0080df13700f00d06c0d30360001ba3392c90741840a711e09309106f0001f41e81f21ec1f05bf09126f2842fc2ba2fb0dc3884523cc24311e1320d814206c00402e00a00f00d06a0001ba3392c922806c14215000c3e824c2152b12790360001ba1be91407559c1420ea2cc47f1321090df1aa1e30da11400402e0d30003390062280750a54581320ea3dd0d81412813e80df47e15011e1420ee24916606d21214c00402e00800906c32000000f00d0d30360001ba3392c92281840a411e12c03b0003392c92281840a443b14c21247e03b28103c08c07a0f60bb16918a0093200000060080360003399140751840a403e3360dd11e07a05f1ce1350000009141840a403b3360dd1f30bb00c0990150d11793cb0ed02a2371a605828f3a437a3e74420520300022ac09339d1f603804c03106f07d05101711702906e04101c01b0221e30ef1e11e00ab1aa2412692980f30df11e0bb3412ef56d0dc38321b0e94523cc24306c4b500300402e00f00d06a0d30001ba3392c922807406c1b30dd0151470460c72920610023c844e0b10b80fc15d06404835456e35b13e37e4e74b23770891233f20752fd2303a30b531820a3bf18d0e700300400a06a4b502e3cc0e924306c00f00d0bb0d30001ba3392c92280740dd11e0bc03b00203c06032c01749f32511e47218528f00b23705837f4424c837a5203e707f0ff0595572fd0701a926818c0df0bb07a00302e00a00e0e92430dc4523cc06c00f00d06a1b90d30001ba3392c92280740a40bb3ea3a902104c03101704d0620435190aa0e807e05702e0ab0f31e02981e12690ef2410003390740aa0a70db22740a40e0054164201f311e00c11e15e1b10152634974950c714c1da2bb0483b035249113e4ea4414e637718132f1290a216719802702a23f0ae1530661c613001a01800222f16a18214e3e505c2401ec18b1a700300406a4b502e07a0e924300f00d0001ba3392c90741850a40dd0bb42f08a1632fa0922b80302ac41f1f611701b1e30ab1aa0f30df16d25256d12d2210e90bb06c4ee00000f00d0d30001ba3392c922807418406c42f1fa1b62222f91f91f82b70b01b52fd0b511911814006c2522210bb00000f00d0d30001ba3392c92280741840dd16d3923c82b002a3ae19f4183a42820922b80520302ac41f16c00256d39d0bd01701c01b0221e00ab2980f30df0bb15000600300400800f00d06a4b502e06c0d30360001ba3392c922807418403e0bb2331281340a706916815d0e20e807e05700f00d02201c0411e029805606e1e126902b0290ef2410da1e31aa0bd01b0ab0f30003392c93012280a503b4230db0711f316c23036644e0340c00b10003010db0aa0711f322b4191683c80550640480d30003393012280a50711f340715d1570400110eb2f70db4b210334c2043e143800a00500e3990008de0083d03e23d400511b10408705b33d4c800b0ba09406b10e52000a00e00000f00d0002c918403b00840b40f4174213d01823e23d510049f0e25572fd10002e05107d1b90d30001ba3399142280740db6ff5bb5bf7035c770b7155d17170a70e601c1e007e2d710405905b4c808411509803d0bb00b35b49a4b204f0890b03f207548f2fd0e60b520a1180e700a00e00d06c0d30001ba3392c922807418403b0dd0bb07e01c1041e00872d733d05905b4183222b80bb27300000f09404f00b49a08920a0b01180201a10aa0290ef17107f35b0794b23f20750e748f00a00d0002c91840a503b0dd40b2271820bb1ce0f607a08c0ee1660451c11090060df2210701102fd01248f06c37100500800000f00d0360d30001ba3392c92280741840a406c06707705f16918a0001861843cf0dd03b0a708c0071f42751f318506c0700df11b1cd08c25228138300000900f00d0d30001ba3392c92280741840a400806c42f1fa1b62222f91f91f832f0a21980ae06613022f16a18205c2401ec18b00000f00d07a0e90002c91840a4,
0x117e0a606006529c0003020742f691403e3ea45730044106f17d00c11f0ca05d0d10ad1dc11222917b1782d60151bf02526400213503104c04106e1e01e12d73170590ff4c846100306a4b52460090060083e800402e23031834a46f00e04f3f248f02322a1620d915056d4220b535b02102b0ef17107f0360001ba3390740a591403e0dd2273ea0033002c043c3d517c24414625634416e35800094a0743003d50711b22fc44017b2b90350bf14a1fb27a0a709b44e1060c02bc1fd0003392c82ca03b4234844880aa1f32c007148f2fd1782441110990320a60960f203e06529c00094a07491403e3ea45730044d44506f1350df0703d507a2fd0f00f602308209f00f08c0d30003392281841ba0740a408c00c0500150ca05d0a80c70ac00203105501704304832509106306408513e16713a02702a04447201a01800b14e4c800e5203631020590d53f248f0235571b43dd2fd4871e00701aa29818c0df13507a56d12d0e908c4ee00000300406a4b502e1b90d30001ba3392281840740a491408c0071751d31d200018418617c54b1670404cd4ca4cb1cd00e0002c818403f8de14728a17d13a0404cd4ca04f4cb2f61cd0071f42751f318504b06513f0393ed48a00b01249a0633710c30780680a20ee0673d500e00500a04702f03706603c07700213502c34a2303a316a4051693e505c46f3183bf1ec18a00306a4b502e00008e07a0e908c0001ba3392281840740a49140dd13503518e14a0070a73983971760a013a19f19e0931130a40a302f23036608911e02a04447201807a56d15b00b14e4c800e5203631020590d548f0235571b43dd2fd1e30701aa18c0df08c42c15000606a0080000091b90d30360001ba3392281840740a491403e08c0951310f600042348f0ab15b0070c90f90330d01a00740fc2ee0640930c20b404703734a3a33c03fc27d12320612b0662f812516a0403160eb27e0b010349a00e02347204400018418603b1820db22728a0050a75b61f01f43e211e00738e08803317a0690740c513a0640930a40a300000600842c0440360002c818491403e5b61ec1f01f440b5c811314a0350a72252240b11052920b807b0dd00c1b30490500a811e2fd1131bb04f19e2f60b30a000713614506c2030320a603e06513f0393ed00b01237148a49a00509b0c30540780460680a202c0021020c804709002f08603706615b05f3e508c07a2c734a2303a316a16946f3183bf1ec18a0030044b502e00642c47e3ce06a3200000090080d30360001ba3392281840740a491403e0dd08c3ba0ca11f0ac0f203104c0430621e01e12d73170590520ff10d4c846111e30f01700402e07716918a00e02c0001ba3391bc0dd0a71f106f00328a6c922744011e4060300b70d30001f15b42276fe3d411e1e131706210d05e04c3221c405200c24f04905052e0a81130044b502c1671c618218b04b06c20309b0c834a46f05409023031803203e0a60460863a33bf0650023e500302e0001ba33907491403e0dd0a71f10080033ea45728a6c922b1133860e41da12f4970b80fa15e0dd3ba1b30ca0ac24f0524c803030f23400402e07716918a12915316a1ec0460863a33bf09b0c834a46f00e02c0360001ba3391bc91403e0dd0a71f106f0033ea1b230142128a6c922b4401130dd17f1b302425929c0040194b52460001ba94a07491403e06f4462fe1b22fc30006c01814e06436309101303805103023304d04351914b01d0210310170123660d71a309d1102302143841781c11f02ae26f0b611307a3b60061fc1ba17e4471ff15421e2271bb0ea05a0ef01e0281e00140ab0100d84aa1412411a926829818c0f310a14242d0df11e13717906c06a00000837100f00500d00402e0360d30001ba3392c906a1410df05a1092ef0b621b4523cc0d30009142291851793a405203047c14e2ac41f05536314c04801316d00239d01701c01b02207a11e56d3b615421e01e1e00140ab0101a929818c0f310a0df13700300400000f00d06a06c4b502e0d30001ba3392c907418411e22323328001010a01418c02826805a1412ae00600800f00d0360003392c92290db03e3e20a540616d27602714e05536304801301418c1e02980003393012290db0711f340714c062,
0x13a33c02d23fc27d0c332e12306820656912b2f851c1250400eb27e1031220540f12290ec01505502527c03317a3c80740c502a24e41f00b14e33946104f2e236300e00a0ff0b70d53f221648f0230e800239d0e656d04c0310170da15b02902b06e05604101c01b0221e30ef1e11e00ab1aa2412692682980f310a0df0b01500060030044b524602e08c0080d30360001ba33922818407491403e0b023036630a0890000db0aa2271f270d3e312238e0071a608800c06914707b0b10760c000402e00000600842c06a0360001ba3391841bc91403e4410712c017c1b22fe30144e0f149a3360a236615203416a0c03160b110f1290a716f14a1da0351a018e2da0f90070e803317a0740c504823e05519b00b3c807c02a3893a446152000e00500a12105203002c2ac41f07e0f12fd00000900600842c06a01b01c1e02980561e126911756d15b1e31aa15000239d0170220ab0f30df0b008c4b500400302e0d30360001ba33922818407491403e2260e812504012b0eb27e0681030613363a33663fc03403f0460c00b20b10b80690d00880c902e00e52003001b0ab0f302c0003390740a503b0db0aa07122b3011f100547217f0e821d15d0e807e0570003392c82281840a591403e5bb5bf5c70713011f307e1ed19a3f71121e52c50f12310121d02e210b2a61ac3712f62180824dd0fc0640f00ce21d12217c0e807e0572dc18406a01b01c1e02980561e126939d0170220ab0f30df0b008c4b500402e4c04f32fd0d30001ba33922818407491403e2263000f13c839202a2b03a41010b907305203002c0632ac41f4b502e00600802201b0ab0f301c0411e029806e1e126956d15b1e31aa1500d30360003392281840740a591403e0db36c3001f21843221dc1120d10ad09905d00c05008b1800cd1631fd00b4690ba2f404f06b2f60fc0150251ac00e2183c80820640f021d1220e807e0572dc06a01b01c0560310411e029804c06e1e126900239d0170220ab0f30df0b008c4b500400302e4c02fd0d30001ba33922818407491403e2263000081f317c00c0ca11f0990ad0d11121dc4c84610001ba1be1bc44544d0712922ff1b228a0033d51633f113d18116700000900600842c0360002c818491403e40717c0fc09b10627a0e44ff17815d0021632d61bf2ed0fc02102b0ef17100b07f35b49a22a4b21020890b01620d93f207548f02356d3dd2fd42234a2300b546f31820a1180e70030044b502e08c00000600815042c06a0d30360001ba33922818407491403e0dd0b00c044e0b10004840aa1f33010714191783171e10ff06e32204c0590f22d70991e000c0410490500310a852e0170220ab1a80b716303203e00402e02348f0001ba3391bc0a50dd22700345706f16300c0ca11f0990ac0f203104c04106e1e01e12d73170590ff4c846100402e00e04f3f248f0230001ba3391bc0a50dd22700306f1b23d51630610460fc30b0d00540f70c908f00711338e05705101b0ab1a80b716319713d3f118100217c1671780030044b524602e00000900600842c06a3a33bf23031856d42235b00b49a08920a0b01180230390290ef17107f4b23f20750e748f2fd1023dd0b508c0d30360001ba33922818407491403e0dd3000fc0610460fc30b0d044e11a1d40a700714a17603519e1632fa39f1c307e0e801c0561e01e12d73170590ff4c846100402e3a33bf23031800e04f3f248f02327313d3f118142c06a0091670000060080360001ba3391841bc0a591403e0dd0aa2271f300330017c0713d51630072422d900000018491418217c2c118113503104c04106e1e01e12d73170590ff4c84610b71a80ab02201717d01902e00e04f3f248f02302102b0ef17107f0003390742f60a591403e0dd2273ea00330006f17c0fa00c1a507b09b07627a44e0bf0a71b814a0352252241050fc06104609e1b318001517802500217d2d61bf35e0170220ab1a80b717c3c80640740b303300300401906a4b524602e0090060083a33bf23031834a46f22a1620d915056d42235b00b49a08920a0b011802302102b0ef17107f4b23f20750e748f1023dd2fd0b50d30360001ba3392280740a591403e0dd30017d1780cd08b25926d04900094a3003d44410712fc1b91800241ba,
0x12ff56d1541e029814e36301321d02826821e01418c01e1a900001010a0df13701f08c0aa06a0d30001ba33907402d3a81120760ad07b09905d00c05018008b1fd0cd16346900b1ac0150ba2f40d502539202714c2763720642dc4bf15400600842c00a00e06b14e36301304f0121ee2722f60fc21d0282682ff21e01418c01e1a900001010a0da1e31aa01b01c05602b0290ef2410310411e029804c06e1e126900239d0170220ab0f30df13701f08c0aa06a02d4b500400302e0d30360001ba3390741f304a10d32206205204c0432c203147b00205504802d0175190300b502104d00b0390ba4b202a02751401a01842307a0030040ab0f31e12690ef2411541e029800a06b14e3630130121ee2f60fc21d0282682722ff21e01418c01e1a900001010a0df13701f08c0aa06a4b502e0d30001ba3390740a402d00c0fa07b1a50762b509b0540c809034a2303c036642704a01d0710bf0a72611b814a1fa0354ce43104046056602d01502500217d0030040190090060080b300e10b04f4b524602e07002701a02104d0394b20ef2412f748900b0ba02a01807a14e36301306b00a0121ee2721332f60fc21d0282682ff0175190300b551442321e01e1a900001010a0ab0f315401418c1e02980df13701f08c0aa06a0d30360001ba3390740a430002d00c11f0991800d11111dc25722902d04c06210d3220041e12694b500b0ba06b01502500217d0175190300b50ab0f302104d0390ef2414b202a5144230180121ee2722f60fc00a2ff24601900302e02701a07a1541e029814e36301321d02826821e01418c01e1a900001010a0df13701f08c0aa06a0d30001ba3390740a43003d902d10522502d0353fc14a3a30a70863c404607609e07b1b300c0494562772572cd57c0040090060080b34b501502500217d0175190300ab0f302104d0390ef2414b224601900302e02701a32d4cc0402511832f74890b500b0ba02a51442301807a1541e029814e36301306b00a13304f0121ee27200e2f62ff0fc21d02826821e01418c01e1a900001010a0df13701f08c0aa06a0d30360001ba3390740a43003d944402d00c0ca11f0990320ac0f203e0020550480b503104c04306205210d4c84610030041e126900e04f4b502e02701a00b0ba06b02104d0394b202a01814e3630130121ee2722f60fc21d02826800a2ff51442321e01e1a900001010a07a15401418c1e02980ef2410df13701f08c0aa06a0d30001ba3390740a43d50b53860cc02d3163fc16a04a3a31533c008612934a0461870c809e15e09b1b300c1061ab2bc14617b16e2291630150250021350030044b524602e02701a02104d0394b20ef24104c06210d4611e12690310430524c800e04f00b0ba02a01814e36301306b00a0121ee2f60fc21d0282682722ff51442321e01e1a900001010a07a15401418c1e02980df13701f08c0aa06a0360d30001ba3390740a43d53000b500f4b120b0002c81850aa5550d806d2fd3e824902341b29900f0af0aa08c00402e0d30001ba33922818408c32c49f1f636147203c07a12d0e90b000b4c814e0d51e30593635571b41aa18c0df0cf13204f00e1023f248f0233dd2fd55503b0aa1140d83ce3204ee14200900000800402e06a08c1b90d30001ba3392281849140aa0174b851906405749f1130a402f23036608902711e02a47201a01807a15b42c15000600402e42d00800004f3f248f0230ab0f31e31aa0360003392c81840759142270a40db3d53d147200503e0b038824947e06d2120040001ba94a07503c2ca54868c43a0aa0df41f0b556d2fd0f602302c09f00f0aa08c0d30002283391ba18407408c14e36324e0df0e70754b235b0aa1850e813e16713a04f1023f248f0233dd2fd0e612d0b04ee00006a08c0d30001ba3392281840749140aa4b207f0751710e70df1aa0ef1e30291170aa1f63f248f0d30000a54222270064201f30aa0071f42751f300018418617c5640e816713a13e46430440d3993c807c02a3893a452000e00500a12105203002c2ac41f1f639e1171bf01c01b1e30ea0161e00530ab03a1aa1411a929818c0f310a0df0b54f302e06a08c12d4ee00056d0e90b00d30001ba33922818407491422b0e61b309e2b50460de06134a3b7,
0x11b42fd09e05f07000d0df0540f604a00600824300002d0d30360001ba07422891403e2c90a73d505f1bd4865194a516105109329547d08502a04401a01814e36302605504809000252e0160031a94ac56d0f630602d0010ab0f31e02981e12690001ba0742289148de1f20a70db3d54073d122b09e2290ec01505502502636314e01a0850634b52464f305e26800252e0161a93064ac02d56d0f60030010001ba0742289141f20a70db4073d122b3000900111ae0f80db0ce0d20c405f00552000d0001ba07422891403e2c90a73d53d005f5110850e509001a08c14e03236309702604b0551003e904807105f4b500d1e02981e126919f09217500252e01606a1a93064ac0df05402d56d0f604a00300130d1b05724eb16713d1260700002430060080360d30001ba07422891403e2c90a73d53d000805f14e01a36308502606305f4b50014f306a0001ba07422891403b2c91f20a70db3d54073d000830005f0111ae0f80db0ce0d20c40700830c500600800552000d0360001ba07422891403e2c90a73d54060703860e40b81da1060b216f07203f10f3c03fc31634a3a316a0470370660fe0cb0a90ca04401a01814e36302602501509e47d0bd4b210e0710704b500a00d1e02981e12694a900252e01606a0830c51a93064ac0df05400600824300002d56d0f604a0030010360d30001ba07422891403e2c90a73d54060080701000981011040620b929509a04309309156d19f09205b4c800b0ba06b10e00a00e52000d0bd0f600033818403b2c91f20a747b4833d54213d00083e21ee6fa1e81ec0ca09e08c56d0f61e02981e12690001ba94a1bc8de1f20a70db3d54063d022b0713011f01b209e0981041000b910104306205210d5114ba19f09246105b4c800b0ba06b10e00a00e52000d00033818403b2c90aa0a747b4833d54213d00083e21f10bd09e2eb09009347d02d0b556d0f60001ba94a1bc8de1f20a747b4833d54063d022b0713011b21ec1f009e00c36f3d131d02d0040001ba94a1bc1f41b21e90b51934a23ff28653d53c53b09342004456d0f60003381f20a74063d01ec1f01ee4735b609e4d800c2952a42a509304401a01802d00456d0f60001ba94a1bc8de1f20a747b4833d50713011b21ec1f01ee47209003f3fc09e3a31b30372700cb02d0040001ba94a1bc1f40a70db22b0711b21ed08c0930780a40a302f23016121a3663c40340c00b10a712856d0f600003b2c91f20a70db22b0713013e307147d09310d0fd09a0621011c312746100b0ba06b10e07004401814e36302627306305f2dd4b500a00e1e126952000d0330744f300252e01606a0830c51a93064ac0df05400600824300002d56d0f604a0030010d30360001ba07422891403e2c90a73d54060083000703663360343680a712800100007491403b2c90aa0db22b0711824723e30700d51b42fd0d30002280db3d022a06a0863a314d3fc10503f14925a1d64b23e100b16322901502500252e06301605e4f30030044b524600a00e2681a94ac56d0f630602d00152000d0001ba07422891403b2c91f20a70db3d53d000830043c22b05f4f730214d08523f08601a5114ba22f3a314e05f2403bf1a700033818618403b0aa0a70dd0540073d92f54140161f81711c02c52c30ef2e34df1ef1700114ae1202a721012641923213d0e80923da1760a019f19e1480bd0ab1a803a02e1111fc0ca05d0960ac0532d71e03461543f43832932c42812b233300233024d19747e4a04255312d32941e81084fb0ea34a07223003422f12403f18214e02616942247f46f3c131820a24011918d18b1a70e718a0df1aa1e315b0e12dc2a12a029e02d00900300100600815032024300000a00500d0d30360001ba07422891403e2c91f304a0c704801502400c17e0500603800040194b52460025310030001ba07494a43c44644e4072fe1b41b82f82fc44102e5190300174c809d05235c2140430d70310211a304d2d800b03909c0ba4b202702a51401a01842307a4aa02d04f01214e06b1ee36327200e00a2f60132ff0fc21d15421e0ef01e0281e00140ab0102411a926829818c0f310a0df00013701f08c0aa06a00402e0d30001ba33902d47c3923a40520302ac51404a01c01b02d02e0ab0f3,
0x11f23d43004070f136623008902f11e11302a47201800b14e0734c852000e28736310232505948f02306a1b43dd2fd09042c56d18c0df05400600824300005f02d0d30360001ba07422891403e2c80aa0a73d50902f42f654445e0be0f01934861bd2095194a64a51610510930e147d5110850e501a14e3630260550480740330c00d709000252e0164f40034b542c1a94ac56d3060010ab0f31e02981e12690df05400600824300005f02d0d30360001ba07422891403e2c80aa0a73d522b0900be5252950e50003380aa0a747b4833d56fa3361eb0e13d71820d61c61862be2bb2350e00070f91a00e65114ba0d50e10c00010df05400005f0d300033891418403b1820aa0a722b0713011e817c0c031610f16a16f1531da2880000a70db22b07130133740d0e60070c90f90d01a00b81da0b216f03f10f3fc3163a316a0370660cb0a900018618403b1820a70db22b07130117c1ed0e11934d35ef4d44d64d50b549902d56d0001ba94a1bc0aa0713011e90d716322901500b0250ba0260d206b3632f652000e14e08201a0f00850900fc0d70630044b52462434f305e26800252e0161a93064ac02d0030010001ba07422891403e2c81f40a70db1f23d522b30009036302614e0550180ec02a0cc07008c2290710330744b524624300600842c1e02981e126905e26800252e0161a93064ac02d0030010360001ba07491403e2c81f40a70db1f23d522b3003374060d70111ae0f80db0ce0d20c40cc0055200f422924605e26800252e0161a930602d0030001ba07494a0a70db4413d522b3001b21f13d00cc3a33fc03703f06825a1d64b23e100b00a16352000e0f422924600252e0161a900305e26830602d4b50040001ba07494a0a70db4413d522b3001b21f13d00080cc07047d02d0b507103307400600842c2430010360001ba9141bc03e2c81f40a747b4831f222b0713003374061ec1f00700070f711a0000009141bc18418230017c1b307117619e00721d2601010b93ba0620432a42a509a09109302d00000400124342c0330740060080360001ba9141bc03e2c81f40a747b4831f23003374061f01ee1e81ec0700e12dc2a12a029e0003380aa1f305f00b32211b1de20122b06204352509a07c09109351f2655110850e504401a01814e3630260554e90480710ca30d0741d21b003307000252e01655705f1e11e00ab3064ac1a92692980f30df05407a56d0f604a38900500a00d02d0000030012430060080361b90d30001ba0740a422891403e2c904a09107811b2f002f00b2303223663a50341dc1120760d10ad07b09905d00c04905008b0cd0b508c22901502502636314e01a0850900630044b524600a0051e02984f305e26800252e0165571a93064ac02d56d0f60030011b90001ba0742289148de1f20a70db3d440740f3000ca3d71820d61c61862be2bb2350e000703d0421150735190305110d50cc0c00e504401a01814e3630260250150ca0704b50ab0f308405e26800252e0161a93064ac0df05400600824300002d56d0f60030010d30360001ba07491403e2c91f20a73d422b17c07009347d56d0f600033894a1f222b0711e81ea1ec1f00d50d00b80c90b200703f03d0423fc1153a30730375192650cb0510ab0f30df0540d300033818618403b0aa0a73d469222b07117c30132c1ed0cc0071341d40e00690d02350b10b82bb0c00b218603403f0d63663fc3d72303a318202f0371300a30b413800018618403b0a70db22b07117c3011eb0c00934ba4a74a20ca0b508c56d0df0540f602d0d30001ba18694a1bc18403b1f20a73d469222b07117c3011b20ca3d71820d61c61862be2bb2350e000703d0421150735190305110bd0ab0f31e02981e126908c0df05402d56d0f60d30001ba18694a1bc18403b1f20a73d469222b07117c3011b232c0ca19350c4d847600c0623012a42a54a309a04309309147d02d0040b556d0f60001ba94a1bc1f20a747b48322b0713011b21ec32c1f00bd0070f711a0702dd0004b50012430060080360001ba07491403e2c94414453d444d07117c3000705ea00700c26004905008b0cd2290000044b52460012432dd0060080360001ba07491403e2c94414453d444d07117c3001b207001a14e085363287,
0x11b42fd06f0aa0700df05405f07a0e904a00002d1b90d30001ba0740a422891404a26008b0070cd0982291e60150ca0250dc0260bc36304514e1760a036201a2862361693fe07303c5190ee03032806f08220508c00252e01605e0000034b524608e05f2681a94ac56d0e930602d0010ab0f30aa0001ba07422891403f0a70db2c822b06f1ac3ff25351f23119c01207c0a50e605804f2a606b2373522360902f61b03240a008d06f05f0ab0f31e02981e12690aa4c008a00252e0161a93064ac02d00356d0e94b50010b710a38937100508220508c0001ba07422891403f0a70db2c822b1f006f0712470cc09e13e1670900dc0bc04536216903c0ee52032802c08c0004b508e05f0aa00252e0161a93064ac02d56d0e90030010001ba07422891403f0a70db2c822b3d508c13a2f60aa00003f2c88de28a17d09013a2f60e85201850be04b1930971bd03251908c4a64a54a40510900ee03c1693620450bc0dc08d02d00000108e56d0e90ab0f30aa0161a90001ba9141bc03f0a70db2c822b0713d51f008c5254a20be0d509005f02d1e02981e126908a56d0001ba94a1bc0aa0a70db22b0713d51f03013361ec09044557507154524759008c50408d2e400156d05f0e902d1411aa3c546e12d4ee0000001ba9141bc03f0a70db18422b0711f030008d30b0710342ab03f1b036628f3fc2372301013a30b902f0620370430a309a0b40910d50041e02981e126908a56d0012e405f0e902d1aa14112d4ee0000001ba9141bc03f0a70db18422b0711f03001ec08d02636302514e0150180b50440001ba94a1bc1f40a70db22b0711e908a42f3e73f008a08d25207328708309228132506a5573dd2fd07000d00000907a05f0e90df05404a02d1b90d30001ba0740a42289142c907037f3e118500b04b3220972011de06203204352509a0bd0910d52650e501a14e36302605504813e3da2aa0c03280ee03c1693620450bc0dc0d74373cc07000252e0160034b508e07a05f1a94ac56d0e93060010ab0f31e02981e12690df05404a02d00a00d0d30001ba0740a42289142c922b0703e100b37f4611851de04b1930971bd03206251908c4a64a54a40fd05109052002d56d0e90ab0f31e126900a00e0161a90001ba94a1bc03f0a70db8de22b0711850083013363d50c002636302514e01501a0bd2954a20d505f1e02981e12690d732802d0001ba94a1bc0aa0a70db8de22b0713013363d51ec09008b0cd2602290070150980251e60260ca3630dc14e0bc01a12c0850ee5114ba06f2a239808407013e1671cd01216b25211012d2214ee0004b524607a05f3ac08e37100500d05e26800252e0161a93064ac0df05402d56d0e904a0030010d30001ba0740a42289142c922b1840704a20d50bd08c03209704b0d706f4b505f1e02981e126900252e0161a93064ac02d56d0e90030011850e80000001ba07422891403f0a70db8de22b18417c3d41f006f08c0d506f07103804309804d0b91e60800ca2e44b505f1411aa1e02980ef24100252e0161a93064ac02d56d0e900300112d4ee13e1671850e80000001ba07422891403f0a70db8de22b18417c3d41f030006f04039533f3a734d00b12a5171560112f43402831b71fb52946358f08a08d40d09e52009200800a00500e39900d4c321b0090001ba0742289140a71f20db2c922b1844222c003a0084073d50700ee03c5114ba16905c18a08e07a0e90003380a491403f0dd0540df18a1aa1691e32c715b05447e3ce04a3201502430080000090d30360001ba0740a422891403e04a1de32220106200b04309a07c1ac0910d551f2655110850e501a14e3630260cd0552041bb04813319e0742f60a00330c00d707000238952e0050160825530b755720509005f1e11e00ab3064ac1a92692980f310a0df05407a56d02d0000034b500124300600842c04a1b90d30360001ba0740a422891403e0aa05432d3c41120690760ad08807b05d00700c26004905008b0cd07022908c0710330740f10630000044b524624300600842c1e02981e12694f305e26800252e0165571a93064ac02d0030011b90360001ba07422891403e2c81f40a70db1f23d430007030d1b00ca0fc2430060080822050360001ba07422891403e2c80a70db,
0x10360000a59141f41f20dd03e2c922b06f3d41f03014061e83353eb40b1ec0980402511571cc17218301100b48a13928925c08f0610a30b40930984b23993833a33bf23031800a00500e0000a51f41f20dd8de3d41f03d01e83353eb1ec3d90080981cf3a63ed00b11b25d2890de08f0c20a423031834a46f00a0000a50dd8de3d43d03353eb3d90081ef09814d0611050681491d60390290ef17101603e0320982282b609e0990121101c148332807002d16918a14e1a73a33bf00600832000037100500d14424303f18d03420a0723c10024510490030010360001ba0749140aa0dd22803e2c922b3d507009810400705b0204c81a100b0793e11d61491050b80dd1361451b30000044b500124300600800a00e52000d0360001ba07491403e2c91b844644e45206f3d50083d030142140f1b20981d60e30920dd06c1b320308b0044b500d14424303f18d03420a0723c10024510490030010001ba0749140dd03e2c922b3d51f10083d030009e0850c508108302a0000a547203b2c91f13373d10990ef17102944d0390a60000740a50720dd22b1f12ff3ea0920071430c90f90c60d01a028a14d2880de0611520fe0cb0a909308d08c0330742862c004822808b0380290800ef38b17101603e0c703201505425b07000056d05f02d16a1ec3a33bf34a46f1442430260e700245104900300119f0920060080360001ba0749140aa0dd22803e2c922b3d51f00700071341d40e00690d02351be14d2be08f0611880a30b413818218b3a33bf2303180000a51860dd18403b33717c1eb08d3cd28a1be3020de08f1890c20a40d400800022f24023031834a46f2430000a59140dd03e3376ff4217036fa1ef08c36929c2dd00600803600007491403e2c906f1b330008b2d70531e00ac01c05d09100c1c70b50044b556d05f02d0024510490030500540001ba07494a0aa0dd22b1b81f01b205422d1d602b4850ef0831710c501604803e0c725d25c0320154020de0611c74a40fe0cb07008a0634b505f02d3a33bf34a46f0054f30260e700245104900300152000d0001ba0749140aa0dd22803b2c922b1b83d51f03360701934d34d44d64d50b549902d56d0001ba94a1bc0aa3363011e908a0930a40b408f06128925c10e1d64b245e22d3ff4010834020c513b04802b0c70ef01517100c01605d5320ac0532d71e001c0910044b556d05f02d3a33bf23031800a00d0260e703f18d03420a05030f1bb19f0920540024510490030001ba07494a0aa0dd03b2c922b1b83d51f03363011ec1e80700932a41ca1c70b53ba11c0490044b556d05f02d0001ba07494a0aa0dd22b1b81f058405400b3ed0123864a908e37148a49a28a14d2880850ee0050f00c30780680a206732802c3d509354905f56d39c0d44730a94701380e50441080c804702f23f0ae0860371530661c613001a01807703c34a23022f3a316a18214e16946f3182403bf1ec18b1a718a0360003380a70dd04a3221dc1120d10ad09905d00c04905008b0cd22904801505502500252e1e228b22e19005400b11b15a14b36316501308823306901d36623000a1f01a400d06f2ae4ac00607a56d21e15405a01e0281e00140103061412411a926926829818c10a2464b50040030df00100000813717901f04a02d0360d30001ba0740a404900252e0540160033064ac56d00104401814e36301323301d3662301f005a1412ae1a406f02d00621e01e1a901010a00000802826807a1541e029801418c0df13717901f04a0d30360001ba0740a422b05401a14e08536332801351421d02826821e01e1a901010a00005f1541e029801418c0df13717901f0d30003382290a72c806f3221de20106204352509a0910d53282650850e501a00b14e11b15a14b36316501308823306901d36623000a1f01a400d0010ab0f30282681e126905a14156d05f1541e02982ae00621e01e1a901010a00001418c0080df13717901f0d30360003382290a722b0711e82c90541bd4865194a51610510d50e101a14e36302602501522908a00252e0161e105e1e00ab3064ac1a92692682980f32460030df0f53d507a56d2fd2050f00f602302c0f408226b09f26a29900f04a02d0d30001ba0740a422804a01a14e3fe28736332506a557,
0x103e2c822b06f1f01e83d43013354063eb40b00805b4651cb0008de0083e63d914905d2c621100b01115538a25d2892c10de08f1890c20a40d40931de09a06e0561e131705e12e0ed21d0a50960532d71e001c09122f24023031834a46f00536b3cf00738e17a0c542c0330740060080000822052430360000a59141f41f20dd03e2c822b06f1f01e83d43013354063eb40b0081ec05b0b30350071b82240c91b60f90bf1050d02071a028a14d2880de0611520fe0cb0a905b0f00f408203d4020200000094b524656d05f02d16a1ec3a33bf34a46f00600842c13b02b0380290ef17101603e0320541442430024510030010490360001ba0749140aa0dd03e2c822b1f03d503d03a4b740625b08c07d16009308d0332860742c00482280421111fc0960532d71e001c0910004b524300600815c0c70150260e703802908002b0ef17101603e0320024510030010d30360000740a59142f61f41f20dd03e2c822b1f01b33372fe3d11ec05b08f1131be0810a70851fb19e0740350b30a00335e55e707102400901900114e1a723031824300600842c0360000a59141bc2f61f40dd03e2c81f01b33372fe1ec2f82fc3000420111ae0f80db0d20ce0c403d0ec5201ac0052434c00c70150260e72cf40202056d05f13b02b0380290ef17101603e03202d0001ba0a59141bc0aa0dd03e2c822b06f1f01b33d58de03d3e100b03d00a0420380290ef17101603e0320000a59141bc1f41f20dd03e2c822b06f1f01b33d53378de2ff00803d0910fd01c0561e01e12d731705305e09612e1123824c800e5202560000a51f41f20dd22b06f1f01e83d58de2ff0030420cb09306108c14d25b2c046805822828608d0710fc2f60e34b21d60003a33bf24300600842c03802908002b0ef17101603e03200a2560ec0c70150260e70360000a59141bc1f41f20dd03e2c822b06f1f01b33d53378de2ff0083eb03d0111d11af0db0d213c0c402052000522d0be0000a51f41f20dd1f07151e83d533502004027f12522020612b00b14f0941c825d25c0de0610fe0cb09303d0203a33bf34a46f00a00e5200be0000a51f41f20dd1f01e83d53353eb0080200400eb12522010312b00b14f0941c828925c08f0610a30b43a33bf23031800a00e5200be0000a50dd3d53353eb0081eb03d10e38a25d2892c10de08f1890c20a40d422f24023031834a46f0be0000a50dd3d53353eb0081ef0204b207535b3f248f2fd02000a00d04905f02d0e70d30001ba0749140aa0dd22803e2c900d32200b05210d13901c0561491e01e11052d73170b805305e0dd0ac4b21c419605d07902e1a107402003300705b1fc2272282b609803d0420cd1ba17e1150603fb39903a0121a81100ab1c101b09948303032808b08407000203403f0d645102614402d0490032460010e714018d20a16918a14e1a700600832024300000a37100500d0360001ba0749140aa0dd22803e2c922b0200401573ef0114104b22511f703918302900b0ef48a11b17107806801608f06103e1be14d05b0320690d01041450880c90873a33bf23031800a00e03f18d03420a09914e1a739901237100500d2280024510030490001ba07494a0dd03b2c922b3d41f13373ce30117f05b02429c0190010000749142f603e06f2fa2fc2fe3000980071430c90f90c60d01a028a14d2880de0611520fe0cb0a909309e2c008d28622840209803813b02902b0ef0331710744a901604803e0c708b03201505400056d05f02d16a1ec3a33bf34a46f0060081442430260e70024510490030010360001ba0749140aa0dd03e2c922b3d41f008b3fb03a25b40608c07d1600024510030010d30000740a59140dd03e22b3d44213376fa7031ef09e0112710f81594091e40ce09e1271c30ed12e05e31725d1e125c3470de0560611520fe0fd0cb0a909827303d1153fb03a1a80ab02222d22c00016a1ec3a33bf34a46f24300500d0024510030010844a90830c50330740060080360000740a59141f41f20dd03e2c922b3d41f03014067151e83350982112c63ed00b1394b239900a0050008de3d43d03eb3da3e63e100809e1c111040a01209805b1040a50960532d71e001c09115037100500d0830c508700703d033074042115006008084243000,
0x10dd2281f00202360583da06013e05b0480000a59140dd22b03f06f5856c433730103d36d3690714374b500100007491406f1b31822c930003506003a0581a82360ab3da02213e22c0484020200634b54f300c0c701502613b02b0380290ef17101603e03202e00245100300100d0e705f02d0490001ba0749140aa0dd2281f033602002e0540b502d0494b556d0001ba07494a0aa0dd22b1f01b202e40202013b02b0ef17101603e03205402e08a0634b556d4f300245100d0e705f02d0490030010001ba0749140aa0dd2281f03d53360201e001c2d709147427000356d05f0003380a594a0aa0dd22b1f01e81b902e4b210207535b3f248f3dd2fd0d30000a51f25ec22822a00d31705e1e112e06e0ed10121d02e15c01500c1fc2272280980cd1ba17e0500603fb38003a1a80ab01b03004232803d00207203403f45102614402d0490032460010e718d20a3c124300d0001ba0749140aa0dd22803e22b00c14a0350a72252240b11052920b807b0b30dd00c05d1b30090030044b500100600842c0360001ba07491403e2c81b844644e45206f1b62fe3011b200c01603e38b03205104206100245104900300132802d0001ba0749140aa0dd03e2c822b1f13d50420113cf3b300738e05806005b07111c05d3462930ea47f1e31811172f60db1210d20c407c0004b524300600842c03f18d03420a0723c100245104900300138900552002c0360001ba0749140dd03e2c822b1f13373d500906100713614506c2030000044b50012430060080360001ba07491403e18244644e45206f17c2fe1b205d31705e1e112e06e0ed44021d25b4b705b2c022807103307408508102a4b20510390290ef17101603e15c03211c0150420004b514e1a724300600842c0260e700245104900300100a02c0360001ba0749140dd03e2c822b1f13373d57150080510220730ab1bb1a830f03a0000a50dd22b06f33758530144005b0071d40880d006914d1be06108f0680781c810e2f63a33bf23031802c0000a51860dd18403b2c81821f13373d500814605100c0fa07b12f2920e40b10bf0a71b814a0352252240b31050070b813614502405104217f1db0dd1b32030000090040194b524600600842c14424303f18d03420a0723c100245104900300152002c0360001ba0749140dd03e2c822b1f13373d50081b20424ff28a1be0de08f0c307820610327f0eb04012522008512b08100b02a14f4b20e309200000300114e1a723031834a46f00a00e02c0940000740a59140dd18403b18222b1f133728a0086ce1472ff0510071361450240e31c82f60000040194b52462030011db17f0001ba07491418403b2c818244644e45206f8de3d50081b26ce1460421a803a0ab3fb02225b22c04205b03d03802902b0ef17101603e0c703201505402d00d1442430260e70024510490030010001ba0749140aa0dd22803e22b1f003d0535122d70d21e048f2f601c04205d09105124656d05f02d4c003420a0380290ef17101603e03205414424300245100300104908220503d0001ba0749140aa0dd03e2c822b1f033733404206003a0cd1a81ac0ab49e01b1610514c00822050001ba0a51f20dd1842c822b06f1f03d43341ed05109a09305607d1e101b3170ab05e1a812e03a1dc0603221120cd00b0420ba0483df06b0742f603305d1111fc0960532d71e001c0914b52430060080c70150260e70380290ef17101603e0320024510030010822050360000740a59142f61f41f20dd03e2c822b1f01b33d43370081ec0422c009e09322828608d0710fc0004b524300600842c03802908002b0ef17101603e0320024510030010360000740a59141f41f20dd03e2c822b1f01b33d43371ec17c05d0930d40a91381891521882c134739b2c51e42312e22712a60111f213c05b3cf36b00738e3fb03a1a80ab03317a0220740c522d22c0484020630004b556d05f18218b16a1ec22f24024300600842c4f300245100300113b0050822050360003380740a59140aa0dd22803e2c822b1f06c47151e83d433605b3df4b201105d2010411e02d70530960a539f0ed12e05e31725d1e10de0560fe0fd05b34a46f00536b3cf00738e17a0c542c0330740060080000822052430360000a59141f41f20dd,
0x136352f0263c70583d006038756d03a10a05318c05e2680161a90ea1410df00500100c0d30000740aa0a722b06f00d02103e02b0020ef0bc17103b07f0c11074b20fb05f0753f248f00d2ca0dc0b608e0200110051690e718a10938700300c00a00f0010000740aa0dd00510609b0e427a4ff13406915d17800203e02102b0ef2d61711bf07f0c12ed4b20751620d93f248f09505f2fd00d1371500062433870e723031834a46f00501100000300c00400a0d300f0360080010000740aa0dd03e02000203e0bc13f0dc0b608e0110390c13ed48a00b49a01203b0c30780680a202a06704702f03706601807703c04a02007a38710916918a14e1a716a1ec3a33bf23031834a46f00300f00c01500a01f0010000740aa0dd0a401138604b0e40b81da0971060b216f00203e13f13724338712915316a1ec0460863a33bf09b0c834a46f04a0c103600f00300c0010000740dd0a73ea5d003e01137032809305f1731741921ad00502338756d00100c0000740aa0dd22b0050e80a01852360053e704b0c111d05806503e0a80604c74ed3870260e70d614003f18d03420a00245100000f00c0030010000740dd22b0a53390050400eb1253ee10312b40c00b14f0941c810c15f2e52920dd4950b10b82bb0690d02350880c90e000738e18102c42c0240063875203e728138300500e00a01500c00300000f00803600900100007443c43e44644e06f40b3d53eb03e0050111d11af0db13c0d20c45200050150003d53eb0090050c70a10484b20742f603300c00a01500030143c06f3eb18403b2c800817d02c0480c50c70830a11d602401211000c01501f00030143c44606f3d53eb03b68c2c90240b81050dd14915f00c00030144606f03b2c93db02438608e04b0e40b81da0dc0971060b216f0bc00203e1eb0390c13ed00b48a49a0120c30780680a202a06702004702f03706601807704a07a38716918a14e1a716a1ec3a33bf23031834a46f04510910f11803f18d0723c103600f00300c01500a01f0010000740aa0dd22b0a40230bb00624320d05c51e07a00f0080360000aa0dd0a41f00200190010003030190040010001bf00400300100007300300100f00094b00100900f0002cb00900000f00018700000800f00003d00837100500051301f00f01500091500f00e01500029300e00501500014f00500a01500000700a04e00c0008df0155550d806d3e82490040f52fd02341b01f29900f0af01500c0d30001ba00c1311e305f09547f0154fe0ea2492cc06d0201090d80df1424ad00400102d00c0d30001ba9140155552b302d0d814200400100c0001ba91443b0200933d33d44da4dc4db02d42d00c0001ba94a1f21bd01540203813b02902b0ef17101603e03202e0df00200341f4f90f556d2fd0f60230be02c01f26b09f00f00c04902d0d30001ba07400c2d609547a15b1501ce0e90f600c0490360001ba07491400c2290ec04801505502500247b01605e0261b401336314e08128644002a3a43e705203007302b06e04101c01b02232802c0ef1e11e00ab41f2ac4ac3062411a92692682980f30df00c05f56d02d0490030044b52460010d30001ba0749140aa00c13717900c0000749141ba0aa0dd00c04f0902f603507124702443703d21b0120671073710ee00532802c02008e00200c45100d0490034b500105f02d0e716918a0001ba0749140aa0dd22800c47f0ea1e32930da2bd39e2ef0071b01f42751f32371852282b60000024510030010000740a59140aa0dd22b03f3373ed30103d1a803a0ab06001b0cd03005004203d0e309202417f1db0dd1b31444370000040194b524614e1a703f18d2810090120671070ee08e16918a37100502c20303420a0723c10024510490030010001ba0749140dd22b03f1f13371b230002408513e08116702a0901d652002c0000a518647203f1f13370081843eb3da2c83d505000731a2a22252241cd52825200018603f8de68c1843da1822c90424161910001ba9141bc3001b818303d0930d40a91381891521883022882be3b035249137c32432307143703d1f418508002003802902b0ef17101603e0c703211c01502e4b556d18218b16a1ec22f24002600c00245100d0e705f02d0490030010001ba0749140aa,
0x102b0ef2411140da0041e31aa0df00500700f00803600000c0190010d30000740aa33906f0111c547c3c80e202201b0ab0f301c0411e029805606e1e126902b0290ef2410da1e31aa0d300f0000aa0db0a533922a3d143d4072280113c802502a0a13a40520302ac41f0fb10716936204503b0bc0dc01208e01100200738756d01b0ab0f301c0041e02980df0050d300c01500f0030010000740aa33922b00714e36347c0262b03c73a40520302ac41f01102801401000d00624338756d10a18c26801b01c0170220ab0f30310411e029804c06e1e126902102b0ef2411140da0041e31aa0df00500200700f00c0150080360030d30010000740aa33922b03e01116d12821d0a714c16824300601010a01418c02800d56d26800f0360080003010aa0db0a533922b07103e1f30113c802502a0a13a40520302ac41f00d01b0ab0f301c1e02980d300c0150003011f40db0a533907103e22800d07e16c01b0ab0f301c1e02980561e126924300615000f0360080003010db0a533907103e2281f300d27647c14e2553633570270263c70583aa3d00603870170220ab0f30310411e029804c06e1e126902102b0ef2411140da0041e31aa0df00500c0010d30000740aa33922b06f00736601d2302331f01a421d0112ae00601205a02801401017900701600200400d07a38710a18c2681410df00500f0080360030d300100c0000740aa0a400401a02714e0553630480130003010db0a707133922940701102701a02514e0a136306a1b400c0d30000db0a722a07133922800709305f17419200704447201800b14e4c852036305948f01f5571b42fd01200456d18c0df00500d07a00100c00a00e0151b90d30000740aa0a406f00401100738701200100c0000740db0a722a06f03f33900721e01e01401017910a18c1a900000f0000db03f22901213e0483da0c723602705801a06014e0170a136332506a5571b42fd00f00c1b90d30003010db0a722a06f03f3391f222801100737a1b01751d31d223713e43e06403101846714e1a22ad3631940591b43dd2ca0b63621690770fb38718c1e029808e00000300c0d300f0010000740db0a722a06f03f3391f300715a2ae06f3d001f28b0934ac30619005f1731741921ad0112ed21b01215000624338756d2690df00500d07a00c00100400303600f0080d30000740aa0a406f03e00402104d03e0390c14b202a01814e2f63630fc01339f02002801401001f01110a18c2680ef24124300601200d07a0df00500c00a01500f0d30360080000740aa0a406f03e3390112023603bb38d2e71f01a400c0000db0a706f03b3391f12292c902001814e02a36306a1b40d30000db0a722a1f122801f02001138701200d07a0df0050d300100c0000740aa0a406f03e3391f001101d0693660882301651f01a42722ae01e0280102fd01248f10a2681a92430060150d301f03600800f0000db0a722a03e0090123853220f221304c0ac06203109a04309309107d45050251936001720200b0a83bb11b11d2e715a14b1f01a45142ae02056d0ab0f31e02981e126924300600c01500a00f0360080003010aa0db0a722a06f03e3391f01f200802011e08942c3660832300c502f0480a40c749f02747201a01800b14e4c80a152036305906a5571b42fd18c24300600000f00a00e00c0151b90d30360080003011f40db0a722a06f03e3391f01f20082280201661a201119448f3dd2fd0200df00500d07a00c0d30000740aa0a406f03e3391f01f301133336001d2023663bb2302e71f01a442300600c0360080000db0a40a706f03e3391f32290200174bb3e211302f23036608911e42c0830c506447201800b15c14e4c80a152036305906a5571b42fd56d18c0df00500d00619416447e2813833202433870d300f00000a00e00c0151b90010080090360000740aa0a703e3391f01f30086f822801116713e37e27410c0483540760553ca01152652f50301600200d3870df00500000c0010030d30000740aa0a722b00d3d232809305f1731741921ad56d00100c0003010aa0713380160070331d40740d01340880480b80690550b23ca52652f50324300600000103600800f0003010db0a722b07103e33901102a01809314e05f1731741921ad,
0x10df0d30030000000004aa0020000010000db00013700f0030010000dd00317900f00100018500313200100a00700200000022800115015b0e90001e31aa0df0cf03600f0d301e0040000a400002a01851414e14b3633420cd0130481bb00e2ae01000900d00b00624300007a10a0df0cf00f0030050080360d300401e0000a40aa0000095572fd0191b90d30000db1f222800909d01717732500c0010020000db1f23d522700943c3e70641f605732551901701809d14e1773635571b42ca01208e0ab0f33611e31aa00900000800300f00100200c0191b90d301b01c0000db0aa0a703f00051402a15a19509c02701801a14e36301300e2ae06300b54c47a47e1500062430df0cf16903c07a00f00300c00200101101c00d01600900803601e0d30040000a40aa30003e00d36601d2302331f01a421d24315001010a01418c0282682ae00600f0360080000db0a703e22940600e36314e01301a2330273f609c1511952e715a1a44232ae02801401000b10a18c2680df0cf07a24300615000f00100200c0030360080d300401e0000a40aa03e1f300b0b000b14e4c852036305911606a5571b42fd18c0df0cf24300f00200100a00300e01500401e0191b90d30000a40a703e1f322800b03b0040010006f801e11400700100071701c2b30020040010190003380014470020190005eb01b55500200400700022b01928100900d00068d00d37600000d0005490160d800200700045900729d0010050001bd0113830150030003cf00d4af00c00200059c0072a300c0020002fe0054d100c00200043a00415800c0020000090030bc0020dc42b2c716904542218a1090df1aa1e315b3201502430e900438700300900800c0d300003600f00100007400237032841f05f0070040df00556d38700100c0d30000740aa0043c802a02541f0a10e206a01200d00201100738756d02201b0ab0f301c0411e029805606e1e126902b0290ef2410da0041e31aa0df0050d300c00f0030010000740aa3390073a447c05203014e2ac41f36305514c01304801600d56d01b0ab0f301c1e02980150003010aa0db0a533907103e00d16d1a421d24300601010a01418c02826800f0360080000db0a533903e22940601627647c14e3630130112b000602721e3c72ef1f504b0ed0583d831406512e3aa3d006038718f0170220ab0f30310411e029804c06e1e1269021]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_3 : ¬ FormulaSat F_3 :=
  checkW2_sound F_3 kk_3 12 pw_3 (by decide +kernel)
theorem lb_3 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 4 (fun x : Fin 4 → Bool => (60072 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 6 ≤ t :=
  size_of_unsat2 4 5 fn_3 rows_3 (by decide) unsat_3

set_option maxRecDepth 100000 in
theorem lb_2 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 (fun x : Fin 5 → Bool => (4008372936 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t := by
  intro t h
  have h2 := hcs_congr (g := (fun x : Fin 5 → Bool => (4008503976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))) (Bow.relabel_size (![0, 1, 4, 2, 3] : Fin 5 → Fin 5) _ t h) (by decide +kernel)
  obtain ⟨s1, hs, h3⟩ := Bow.gate_elim_one 4 _ false t ⟨(fun i : Fin 5 => (2 : ℕ).testBit i), by decide +kernel⟩
    ⟨(fun i : Fin 4 => (0 : ℕ).testBit i), (fun i : Fin 4 => (3 : ℕ).testBit i), by decide +kernel⟩ h2
  have h4 := lb_3 s1 (hcs_congr (g := (fun x : Fin 4 → Bool => (60072 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))) h3 (by decide +kernel))
  omega

set_option maxRecDepth 100000 in
theorem lb_1 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215830674230536904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t := by
  intro t h
  have h2 := h
  obtain ⟨s1, hs, h3⟩ := Bow.gate_elim_one 5 _ true t ⟨(fun i : Fin 6 => (17 : ℕ).testBit i), by decide +kernel⟩
    ⟨(fun i : Fin 5 => (0 : ℕ).testBit i), (fun i : Fin 5 => (3 : ℕ).testBit i), by decide +kernel⟩ h2
  have h4 := lb_2 s1 (hcs_congr (g := (fun x : Fin 5 → Bool => (4008372936 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))) h3 (by decide +kernel))
  omega


def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [1, 3], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [4, 5], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [3, 7], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [2, 8], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [6, 7], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [0, 10], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [1, 9], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [11, 12]] 13

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 fn 8 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide⟩

end PEqualNP.Outside.V_meta_74859__k8

theorem PEqualNP.Outside.V_meta_74859__k8 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215830674230536904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215830674230536904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_74859__k8.upper, PEqualNP.Outside.V_meta_74859__k8.lb_1⟩
