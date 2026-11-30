import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_98997 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 10 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 5 + k) ∧ ∃ i j : ℕ, i < 5 + C.size ∧ j < 5 + C.size ∧ (∀ x : Fin 5 → Bool, (C.wires (List.ofFn x)).getD i false = (87506751 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 5 → Bool, (C.wires (List.ofFn x)).getD j false = (3939025088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))) := by
  refine ⟨⟨[⟨.or, [0, 2]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [0, 1]⟩, ⟨.not, [0]⟩, ⟨.and, [10, 11]⟩, ⟨.not, [10]⟩], 0⟩, ?_, by decide, ?_, 14, 13, by decide, by decide, by decide +kernel, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · intro k g hg a ha
    have hb : ∀ k' (hk : k' < 10), ∀ a ∈ ([⟨.or, [0, 2]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [0, 1]⟩, ⟨.not, [0]⟩, ⟨.and, [10, 11]⟩, ⟨.not, [10]⟩] : List PEqualNP.CircuitLowerBounds.Gate)[k'].inputs, a < 5 + k' := by decide
    obtain ⟨hk, hgk⟩ := List.getElem?_eq_some_iff.mp hg
    exact hb k hk a (hgk ▸ ha)
