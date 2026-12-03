import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_133950 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20561057 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [6, 8]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [4, 3]⟩, ⟨.and, [14, 13]⟩, ⟨.and, [12, 2]⟩, ⟨.or, [5, 16]⟩, ⟨.or, [17, 11]⟩, ⟨.or, [15, 18]⟩], 19⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide
  · decide +kernel
