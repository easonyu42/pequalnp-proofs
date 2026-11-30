import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_99123 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (1107673848576163839 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (16186148720526540800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))) := by
  refine ⟨⟨[⟨.and, [1, 5]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [2, 5]⟩, ⟨.not, [2]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [8, 13]⟩, ⟨.and, [9, 10]⟩, ⟨.and, [2, 14]⟩, ⟨.not, [15]⟩, ⟨.not, [16]⟩, ⟨.and, [17, 18]⟩], 0⟩, ?_, by decide, ?_, 19, 16, by decide, by decide, by decide +kernel, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · intro k g hg a ha
    have hb : ∀ k' (hk : k' < 14), ∀ a ∈ ([⟨.and, [1, 5]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [2, 5]⟩, ⟨.not, [2]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [8, 13]⟩, ⟨.and, [9, 10]⟩, ⟨.and, [2, 14]⟩, ⟨.not, [15]⟩, ⟨.not, [16]⟩, ⟨.and, [17, 18]⟩] : List PEqualNP.CircuitLowerBounds.Gate)[k'].inputs, a < 6 + k' := by decide
    obtain ⟨hk, hgk⟩ := List.getElem?_eq_some_iff.mp hg
    exact hb k hk a (hgk ▸ ha)
