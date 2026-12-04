# Rodada 37 · Dois centros com números arbitrários de folhas

O alvo é a conjectura de Sumner para todas as árvores orientadas de ordem $n\ge2$, na cota $2n-2$. Para o caminho $x\to z\to y$ com $a\ge1$ folhas que recebem setas de $x$ e $b\ge1$ folhas que apontam para $y$, demonstramos a universalidade em **$2n-5=2(a+b)+1$**. A família tem $n=a+b+3$ vértices. A demonstração inclui o caso quase equilibrado $a=t+1,b=t$, em $4t+3$. A otimalidade da cota para cada par fica aberta. [Teorema e prova](Sumner_PositiveSubdivided.lean) · [Relação de arestas e contagem dos vértices](../33/Sumner_SubdividedLabels.lean)

## Argumento

Escreva $k=a+b$ e restrinja o torneio a $2k+1$ vértices. Para lados iguais aplicamos a rodada 36. Por inversão das setas, o caso restante tem $a>b\ge1$. Tome um vértice $m$ de grau de saída máximo.

* Se o grau é pelo menos $k+2$, há um vértice $y$ com pelo menos $b+1$ predecessores entre os sucessores de $m$. Um serve de intermediário e $b$ servem de folhas. Restam pelo menos $a$ sucessores para as folhas de $m$.
* Se o grau é $k+1$, tome um predecessor $y$ de $m$. Existe $m\to z\to y$, pois de outro modo $y$ dominaria $m$ e todos os seus sucessores. Descontado $z$, há pelo menos $k-2\ge b$ predecessores de $y$ e $k$ sucessores de $m$. Escolha primeiro as folhas de $y$.
* Se o máximo é no máximo $k$, a soma dos graus força todos a valer $k$. Escolha dois predecessores de um mesmo $w$, com nomes tais que $y\to x$. De novo existe $x\to z\to y$. Retirado $z$, há $k-1$ candidatos de cada lado. Como $x\to w$ e $y\to w$, $w$ serve de folha de $x$ e está fora dos candidatos de $y$. Reservá-lo deixa pelo menos $b$ candidatos para $y$ depois de escolher as outras $a-1$ folhas de $x$.

Reaproveitamos as rotulações da rodada 33, o lema de graus em um subconjunto e a prova da rodada 36 para lados iguais. Consultamos o repositório, a Mathlib 4.8.0, [Dross–Havet](https://arxiv.org/abs/1812.05167), [Trees in tournaments](https://doi.org/10.1016/S0012-365X(00)00463-5) e os [certificados de Mat](https://doi.org/10.5281/zenodo.24663659). A prioridade bibliográfica da fórmula específica fica em aberto.

## Reprodução

Na pasta `rodadas/09`, execute `lake env python3 ../34/verify.py ../37`. A auditoria usa o toolchain fixado, confere os axiomas dos quatro teoremas públicos e revalida as declarações do projeto pelo núcleo. [Auditoria](Sumner_Audit37.lean) · [Log](verification.log)

Registro no Left to Solve como [nota pública 1233191](https://lefttosolve.com/api/desk/board?problem=SumnerUniversalTournamentConjecture.sumner_conjecture&since=1233190).
