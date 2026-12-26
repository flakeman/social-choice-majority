import os
import json
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

OUT_DIR = os.path.dirname(os.path.abspath(__file__))

def margin(ws, vs):
    return float(np.sum(ws * vs))

def main():
    rng = np.random.default_rng(42)

    # 3 canonical scenarios
    ws = np.array([1.0, 2.0, 1.5, 3.0, 0.5])
    v_unanimous = np.array([1.0, 0.8, 1.0, 0.5, 1.0])
    v_split = np.array([1.0, -1.0, 0.5, -0.5, 1.0])
    v_flipped = -v_split

    # Monte Carlo: 10,000 random elections
    M = 10000
    neut_err = 0.0
    pareto_violations = 0
    mono_violations = 0
    margins_sample = []
    for _ in range(M):
        k = int(rng.integers(1, 20))
        w = rng.uniform(0.0, 5.0, size=k)
        v = rng.uniform(-1.0, 1.0, size=k)
        m = margin(w, v)
        mf = margin(w, -v)
        neut_err = max(neut_err, abs(mf + m))
        margins_sample.append(m)

        # Pareto check
        vp = rng.uniform(0.01, 1.0, size=k)
        if np.sum(w) > 0 and margin(w, vp) <= 0:
            pareto_violations += 1

        # Monotonicity check
        v_up = v.copy()
        v_up[0] += float(rng.uniform(0.0, 1.0))
        if margin(w, v_up) < m - 1e-12:
            mono_violations += 1

    fig, ax = plt.subplots(figsize=(8.0, 4.4), dpi=150)
    ax.hist(margins_sample, bins=40, color="#1f77b4", edgecolor="white", alpha=0.9)
    ax.axvline(0.0, color="#d62728", linestyle="--", linewidth=1.8, label="Ничья (margin = 0)")
    ax.set_xlabel("Взвешенный перевес (totalMargin)")
    ax.set_ylabel("Число случайных голосований")
    ax.set_title("Распределение итогового перевеса (N = 10 000 выборов)")
    ax.grid(True, axis="y", linestyle=":", alpha=0.5)
    ax.legend()
    plt.tight_layout()
    plt.savefig(os.path.join(OUT_DIR, "majority_margins.png"))
    plt.close(fig)

    summary = {
        "scenarios": {
            "unanimous_margin": round(margin(ws, v_unanimous), 4),
            "split_margin": round(margin(ws, v_split), 4),
            "flipped_margin": round(margin(ws, v_flipped), 4),
        },
        "monte_carlo": {
            "N": M,
            "max_neutrality_error": neut_err,
            "pareto_violations": pareto_violations,
            "mono_violations": mono_violations,
        },
    }
    with open(os.path.join(OUT_DIR, "results.json"), "w", encoding="utf-8") as f:
        json.dump(summary, f, ensure_ascii=False, indent=2)
    print(json.dumps(summary, ensure_ascii=False, indent=2))

if __name__ == "__main__":
    main()
