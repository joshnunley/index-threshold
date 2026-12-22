"""Type tests for the exact strength of selected interfaces. Invoke from lean.py."""
import re
import subprocess

SOURCE = """import Threshold.BlockTolerance
open RateCut
example (G : Graph) : Fintype.card (Frames3.four G).D =
    200 * Fintype.card G.D + 4 * arcs G :=
  Frames3.size_four G
example (G : Graph) : ∀ i, ((Frames3.four G).miss i).ncard ≤ 3 :=
  (Frames3.degree_four G).2.1
example (G : Graph) : G.atMost 3 → (Frames3.four G).atMost 3 :=
  (Frames3.degree_four G).2.2.2.2
example (G : Graph) : Fields.AnyAt G 3 → Frames3.LinearAt G ℚ 3 :=
  Fields.any_iff_prime.mp
example (G : Graph) (K : Type) [Field K] :
    Frames3.LinearAt G K 3 → Fields.Within G K 3 :=
  fun h => h 1 (by norm_num)
example (G : Graph) (m b j : ℕ) (hb : 0 < b) (K : Type) [Field K] (δ : ℝ) (hd : 0 ≤ δ)
    (p : Frames3.LinearAt G K ((m:ℝ)/b+δ)) :
    Frames3.LinearAt (G.board.directedThree m b j) K (3+δ/2^j) :=
  Graph.prepare_linear j hb hd p
example (G : Graph) (m b : ℕ) (hb : 0 < b) (ε : ℝ) (he : 0 < ε) :
    ∃ j : ℕ, 0 < j ∧ ∀ (K : Type) [Field K],
      Frames3.LinearAt (G.board.undirected m b j 3 0 (by decide)) K (Goal.value 3 0) :=
  Graph.uniform G m b hb (u:=3) (v:=0) (by decide) (by decide) he
"""


def probe(lean, work, env):
    path = work / "Incorrect.lean"
    path.write_text(SOURCE)
    result = subprocess.run([lean, path.name], cwd=work, env=env,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    errors = re.findall(r"^Incorrect\.lean:(\d+):\d+: error[^:]*: (.*)$",
                        result.stdout, re.M)
    if (result.returncode == 0 or [int(i) for i, _ in errors] != [5, 7, 9, 11, 14, 18, 22]
            or not all("type mismatch" in msg.lower() for _, msg in errors)):
        raise SystemExit("Unexpected outcome from incorrect statements:\n" + result.stdout)
    path.unlink()
    print("Rejected all seven stronger or reversed interface claims", flush=True)

RANK = """import Threshold.RankUniform
open RateCut
section
variable {D I : Type} [Fintype D] [Fintype I] {P : Game D} {G : Game I}
    {k e r : ℝ} {ι : I → D} {T : Set D} {Ω : Type 1} {κ : Ω → Type}
    [∀ a, Field (κ a)]
example (hk : 0 ≤ k) (he : 0 < e)
    (c : ∀ b : Box D r, b.Meets P → Payload G k e ι T b ∧
      ∀ i, b.g (insert (ι i) T) = b.g T + e)
    (p : Block.Family κ P r) : Block.Family κ G k :=
  Block.extract hk he c p
end
section
variable (G : Graph) (m b j u v : ℕ) (hb : 0 < b) (h : 2*(v+1) < u) (hc : u.Coprime (v+1))
example : (G.board.directedAt m b j u v hc).PMlow (Goal.value u v) :=
  (G.compare_pair m b j hb h hc).1
example : (G.board.undirected m b j u v hc).HasOrder (Goal.part u v) :=
  (G.compare_pair m b j hb h hc).2.2.2.1
example : (G.board.undirected m b j u v hc).atMost (Goal.value u v) → G.atMost ((m:ℝ)/b) :=
  (G.compare_pair m b j hb h hc).2.2.2.2.2.2.2.2
example (K : Type) [Field K] :
    Frames3.LinearAt (G.board.undirected m b j u v hc) K (Goal.value u v) ↔
      Frames3.LinearAt G K ((m:ℝ)/b) :=
  (G.compare_pair m b j hb h hc).2.2.2.2.2.2.1.1 K
example : Fields.AnyAt (G.board.directedAt m b j u v hc) (Goal.value u v) ↔
    Fields.AnyAt G ((m:ℝ)/b) :=
  (G.compare_pair m b j hb h hc).2.2.2.2.2.1.2.1
example (ε : ℝ) (he : 0 < ε) : ∃ j : ℕ, 0 < j ∧
    (G.board.directedAt m b j u v hc).Maximum (Goal.part u v) ∧
    ∀ (K : Type) [Field K], Frames3.LinearAt (G.board.undirected m b j u v hc) K (Goal.value u v+ε) := by
  obtain ⟨c,hc',_,a,_,bound⟩ := G.threshold_pair m b hb h hc he
  exact ⟨c,hc',a,fun K _ => (bound K).2⟩
end
"""


def rank_probe(lean, work, env):
    path = work / "Transfer.lean"
    path.write_text(RANK)
    args = [lean, "-DwarningAsError=true", path.name]

    def run():
        return subprocess.run(args, cwd=work, env=env, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, text=True)

    ok = run()
    if ok.returncode or ok.stdout.strip():
        raise SystemExit("Invalid positive controls:\n" + ok.stdout)
    changes = [
        ("b.g T + e)", "b.g T + 1)"),
        (".PMlow (Goal.value u v)", ".PMlow (Goal.value u v+1)"),
        (".HasOrder (Goal.part u v)", ".HasOrder (Goal.part u v+1)"),
        ("(G.board.undirected m b j u v hc).atMost (Goal.value u v) → G.atMost ((m:ℝ)/b)",
         "G.atMost ((m:ℝ)/b) → (G.board.undirected m b j u v hc).atMost (Goal.value u v)"),
        ("Frames3.LinearAt G K", "Frames3.LinearAt G ℚ"),
        ("Fields.AnyAt G", "Frames3.LinearAt G ℚ"),
        ("(Goal.value u v+ε)", "(Goal.value u v)"),
    ]
    bad = RANK
    for src, dst in changes:
        if bad.count(src) != 1:
            raise SystemExit("Inactive type test " + src)
        bad = bad.replace(src, dst)
    path.write_text(bad)
    out = run()
    errors = re.findall(r"^Transfer\.lean:(\d+):\d+: error[^:]*: (.*)$", out.stdout, re.M)
    if (out.returncode == 0 or [int(i) for i, _ in errors] != [11,16,18,20,24,27,32]
            or not all("type mismatch" in msg.lower() for _, msg in errors)):
        raise SystemExit("Unexpected type tests:\n" + out.stdout)
    path.unlink()
    print("Accepted seven exact applications and rejected seven altered comparisons", flush=True)
