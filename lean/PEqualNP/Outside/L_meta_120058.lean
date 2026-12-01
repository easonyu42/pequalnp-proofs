import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_120058 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18331681 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [2, 3]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [2]⟩, ⟨.and, [10, 8]⟩, ⟨.and, [12, 5]⟩, ⟨.and, [11, 10]⟩, ⟨.or, [14, 13]⟩, ⟨.or, [15, 16]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [17, 18]⟩], 19⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide
  · decide +kernel
