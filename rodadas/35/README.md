# Rodada 35 · Segundo ciclo

| Opção considerada após a rodada 34 | Prioridade | Impacto | Decisão |
|---|---|---|---|
| Usar os dois lados do pivô e unir os graus admissíveis de vários pivôs | Máxima | Alto | Formalizada |
| Otimizar a ordenação de muitos ramos num mesmo lado | Média | Médio | Adiada |
| Contar apenas os pivôs que são fontes nas ordens 13 e 14 | Baixa | Baixo | Adiada |

Para cada vértice $x$ da árvore, agrupe as componentes de $T-x$ segundo o sentido de sua ligação a $x$. Se as florestas de entrada e de saída têm cotas provadas $p_x$ e $q_x$, um vértice de grau de saída $d$ num torneio de ordem $M$ comporta a árvore sempre que $q_x\le d$ e $d+p_x<M$. O lema local imerge as duas florestas nos dois conjuntos disjuntos de vizinhos e recupera as setas na rotulação original. `Pivot.single` inclui vizinhanças vazias. [Montagem das imersões](Sumner_Pivot.lean)

`Pivot.union` permite escolher a raiz segundo os graus do hospedeiro. Para uma possível lista $d$ de graus de saída, o Lean demonstra a igualdade $2\sum d_i=M(M-1)$ e, para todo subconjunto $S$, a desigualdade $2\sum_{i\in S}d_i\ge |S|(|S|-1)$. Se toda lista que satisfaz essas condições atinge o intervalo de pelo menos um pivô, a árvore cabe em todo torneio com pelo menos $M$ vértices. A forma por subconjuntos independe da numeração dos vértices. [Lemas dos graus e da união](Sumner_PivotScores.lean)

Esta é uma formalização do lema 2 de Ahmet Tahir Mat. Reaproveita o lema de graus e a contagem de arestas internas das rodadas 9 e 21. O obstáculo que resta para uma árvore arbitrária é produzir cotas para as duas florestas e excluir as listas de graus que evitam todos os intervalos. O próximo alvo é fazer a segunda etapa por um teste numérico verificável no Lean. [Mat, §3](https://doi.org/10.5281/zenodo.24663659) · [Rodada 34](../34/README.md)

Validação no Lean 4.8.0 com sete consultas a `#print axioms` e revalidação pelo núcleo. [Auditoria](Sumner_Audit35.lean) · [Saída](verification.log)

```sh
cd rodadas/09
lake env python3 ../34/verify.py ../35
```
