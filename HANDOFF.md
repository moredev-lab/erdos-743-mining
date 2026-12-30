# Local Handoff Guide — Continuing Erdős #743 Locally

This repository contains the complete cloud swarm progress on **Erdős Problem #743 (Gyárfás's Tree Packing Conjecture)** so you can continue locally in Antigravity App / CLI (and switch Google accounts freely whenever a 5-hour quota window hits).

## Directory Structure

- `RESEARCH.md` — Master state of the research, verified findings, and exact next steps.
- `data/743.lean` — Official Formal Conjectures Lean 4 statement of Erdős #743.
- `lit/SURVEY.md` — Citation-verified SOTA survey (through 29 Dec 2026) and novelty boundaries.
- `theory/IDEAS.md` — Proved obstructions (Fishburn 1-step / $m$-step, transitive tournament) + the **Bottom-Up Rainbow Leaf-Arc & Multi-Degree Vertex-Swap** engine.
- `code/` — C++20 and Python experimental scripts (`fishburn_1step.cpp`, `fishburn_2step.cpp`, `class_breakdown.cpp`, `test_all_triplestars_2step.cpp`, `star_exchange_probe.py`, etc.).
- `verify/independent_checker.py` — Independent from-scratch verifier (1,093 passing self-tests).

## Quick Verification After Cloning

```bash
python3 verify/independent_checker.py
```

To recompile any C++ tool (e.g. `fishburn_1step.cpp`):
```bash
g++ -O3 -std=c++20 code/fishburn_1step.cpp -o code/fishburn_1step
```

## Copy-Paste Prompt to Resume Locally in Antigravity (Single Chat, `/goal`, `/boost`, or `/swarm`)

```text
Lee RESEARCH.md, lit/SURVEY.md y theory/IDEAS.md antes de hacer nada.
Estamos atacando el Problema de Erdős #743 (Conjetura del Empaquetamiento de Árboles de Gyárfás) para lograr una demostración rigurosa y 100% novedosa (prioridad 1: conjetura completa o contraejemplo; prioridad 2: teorema limpio para TODO n en territorio 100% abierto según lit/SURVEY.md — p. ej. TODOS los triple stars S(p,q,r), TODOS los árboles de diámetro <= 4, TODAS las orugas o TODAS las arañas sin padding de estrellas).

Retoma exactamente en la Sección 3 de RESEARCH.md:
1. Implementa y ejecuta los experimentos del motor "Bottom-Up Rainbow Leaf-Arc Embedding" y "Multi-Degree Vertex-Swap" (descritos en theory/IDEAS.md §2.2) sobre triple stars balanceados S(p,0,p), árboles de diámetro <= 4, orugas, arañas y árboles arbitrarios.
2. Usa los resultados para diseñar y demostrar un invariante inductivo riguroso.
3. Verifica TODOS los lemas y construcciones con verify/independent_checker.py y realiza una revisión adversarial fría antes de dar nada por probado.
4. Mantén RESEARCH.md actualizado en cada avance para poder cambiar de sesión/cuenta sin perder contexto.
```
