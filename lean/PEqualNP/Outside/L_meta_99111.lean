import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_99111 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (23942274243043167 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (16764896594454700192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))) := by
  refine ⟨⟨[⟨.and, [0, 2]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [5, 7]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [1, 12]⟩, ⟨.or, [6, 14]⟩, ⟨.and, [5, 13]⟩, ⟨.or, [15, 16]⟩, ⟨.not, [17]⟩], 0⟩, ?_, by decide, ?_, 18, 15, by decide, by decide, by decide +kernel, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · intro k g hg a ha
    have hb : ∀ k' (hk : k' < 13), ∀ a ∈ ([⟨.and, [0, 2]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [5, 7]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [1, 12]⟩, ⟨.or, [6, 14]⟩, ⟨.and, [5, 13]⟩, ⟨.or, [15, 16]⟩, ⟨.not, [17]⟩] : List PEqualNP.CircuitLowerBounds.Gate)[k'].inputs, a < 6 + k' := by decide
    obtain ⟨hk, hgk⟩ := List.getElem?_eq_some_iff.mp hg
    exact hb k hk a (hgk ▸ ha)
