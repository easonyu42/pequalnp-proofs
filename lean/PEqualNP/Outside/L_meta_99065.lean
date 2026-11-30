import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_99065 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (366537561943 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18446718409814616232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))) := by
  refine ⟨⟨[⟨.and, [0, 5]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [0, 2]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [2, 10]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [11, 15]⟩, ⟨.or, [13, 16]⟩, ⟨.not, [17]⟩], 0⟩, ?_, by decide, ?_, 18, 16, by decide, by decide, by decide +kernel, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · intro k g hg a ha
    have hb : ∀ k' (hk : k' < 13), ∀ a ∈ ([⟨.and, [0, 5]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [0, 2]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [2, 10]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [11, 15]⟩, ⟨.or, [13, 16]⟩, ⟨.not, [17]⟩] : List PEqualNP.CircuitLowerBounds.Gate)[k'].inputs, a < 6 + k' := by decide
    obtain ⟨hk, hgk⟩ := List.getElem?_eq_some_iff.mp hg
    exact hb k hk a (hgk ▸ ha)
