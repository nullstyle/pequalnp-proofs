import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144794_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circ : Circuit := ⟨[⟨GateOp.and, [0, 1]⟩, ⟨GateOp.and, [3, 2]⟩, ⟨GateOp.and, [3, 7]⟩, ⟨GateOp.or, [8, 6]⟩, ⟨GateOp.or, [9, 6]⟩], 10⟩

lemma gates_ok : FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

lemma size_ok : circ.size ≤ 5 := by decide +kernel

end PEqualNP.Outside.L_meta_144794_aux

theorem PEqualNP.Outside.L_meta_144794 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17908837185407744136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_144794_aux.circ, PEqualNP.Outside.L_meta_144794_aux.gates_ok, PEqualNP.Outside.L_meta_144794_aux.size_ok, by decide +kernel⟩
