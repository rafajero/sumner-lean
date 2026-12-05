# Rodada 68 · Duas escolhas de raiz em torneios menores

A conjectura de Sumner pede que todo torneio de ordem $2n-2$ contenha toda árvore orientada de ordem $n\ge2$. Continuamos a partir do perfil de uma folha e um ramo de 14 vértices, com os 40 pivôs em 38 árvores que a rodada 63 identificou. Adicionamos $r$ folhas no sentido da folha antiga e $t$ no sentido do ramo. Para todo $r\ge0$, a nova árvore de ordem $n=16+r+t$ se imerge em qualquer torneio de ordem ao menos **$2n-4$** desde que $t$ alcance o limiar $T$ da ficha. O mesmo pivô admite pelo menos $t-T+1$ imagens possíveis da raiz do ramo. Assim, para os 40 pivôs, $t\ge12$ garante uma imersão e $t\ge13$ garante duas escolhas de raiz. [Catálogo em Lean](Sumner_RootSlackCatalog.lean) · [Cotas e rótulos](sites.csv) · [Rodada 63](../63/README.md) · [Enunciado-alvo](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture)

| Limiar $T$ | Pivôs |
|---:|---:|
| 8 | 1 |
| 9 | 1 |
| 10 | 6 |
| 11 | 12 |
| 12 | 20 |

Em `c16-224006564`, o pivô é 9, a raiz é 0 e a folha antiga é 10, com $10\to9\to0$. A cota menor vale desde $t=8$ e preserva a garantia de duas imagens da raiz no mesmo pivô desde $t=9$. A fonte usada no ramo é o vértice 13. A nota da rodada 67 registrou a garantia de duas imagens em torneios de ordem $2n-3$ desde $t=9$ nessa ficha. [Ficha formalizada](Sumner_RootSlackGroup3.lean) · [Nota da rodada 67](https://lefttosolve.com/api/desk/board?problem=SumnerUniversalTournamentConjecture.sumner_conjecture&since=1367127)

## A contagem que economiza um vértice

Oriente a descrição para que a seta do pivô aponte para a raiz. O ramo $F$ tem $f$ vértices e uma fonte $w$ diferente da raiz. Precisamos de $a\ge1$ folhas que apontam para o pivô e $t$ que saem dele. Ponha $b=f+t\ge2$. Se existe um vértice com pelo menos $a$ predecessores e $b$ sucessores, basta colocar $F$ entre os sucessores. Os vértices livres completam as folhas em ambos os sentidos.

Se nenhum pivô tem esses graus e a ordem do torneio é pelo menos $2(a+b)-2$, todos os vértices pertencem a um dos dois conjuntos de grau baixo. O conjunto $L$ de grau de entrada menor que $a$ tem no máximo $2a-1$ vértices. O conjunto $U$ de grau de saída menor que $b$ tem no máximo $2b-1$. Como são disjuntos e cobrem o torneio, as duas cotas são atingidas. A contagem interna de setas força regularidade nos dois conjuntos e todas as setas de $L$ para $U$. Tomamos o pivô em $U$, colocamos $w$ em $L$ e imergimos $F-w$ nos $b-1$ sucessores do pivô. A fonte usa uma única posição de entrada. Ainda sobram $2a+b-3\ge a$ predecessores para as folhas. [Lemas `degree_split` e `family`](Sumner_RootSlack.lean)

Se $B$ e $C$ são cotas para $F$ e $F-w$, respectivamente, é suficiente que $B+q\le b$ e $C+q+1\le b$. Escolhemos o pivô antes de receber o conjunto de até $q$ imagens proibidas da raiz. Removemos essas posições do conjunto de sucessores usado para a prova do ramo. Como a raiz é diferente de $w$, isso dá pelo menos $q+1$ opções para a sua imagem com o mesmo pivô. As folhas podem ocupar posições diferentes em cada imersão. [Cardinalidade das opções](Sumner_RootSlack.lean) · [Transporte e reversão dos rótulos](Sumner_RootSlackLabels.lean)

## Alcance e reprodução

A melhora de um vértice sobre a rodada 67 é uniforme em $r$ e no intervalo indicado de $t$. Os limiares são suficientes. Para $t<T$, uma meta é usar certificados de árvores podadas e explorar quando a escolha de um pivô diferente permite restaurar as folhas. A conjectura geral permanece aberta.

Usamos a contagem de graus da rodada 35, a regularidade da rodada 46, os certificados de florestas e a modelagem da rodada 61 e os caminhos da rodada 30. Consultamos os lemas de cardinalidade e imersões da Mathlib 4.8, a verificação de Mat até ordem 16 e as cotas de Dross–Havet e Ai–Lian. Os certificados de ordem fixa fornecem as entradas do lema, que é uniforme nas contagens de folhas. [Cotas por grau](../35/Sumner_PivotScores.lean) · [Regularidade](../46/Sumner_StarPairs.lean) · [Folhas adicionadas](../61/README.md) · [Mat](https://doi.org/10.5281/zenodo.24663659) · [Dross e Havet](https://arxiv.org/abs/1812.05167) · [Ai e Lian](https://arxiv.org/abs/2608.11667)

Execute `python3 rodadas/68/make_root_slack.py` para comparar a tabela e os módulos gerados com as fichas originais. A partir de `rodadas/09`, execute `lake env python3 ../34/verify.py ../68 --cached` com Lean 4.8.0. [Auditoria de axiomas](Sumner_Audit68.lean) · [Revalidação pelo núcleo](Sumner_Replay68.lean)

## Validação

Os oito módulos de prova compilaram com Lean 4.8.0 e avisos tratados como erro. A auditoria das dez declarações encontrou apenas `propext`, `Classical.choice` e `Quot.sound`. A segunda checagem pelo núcleo revalidou 1.989 declarações. [Relatório de verificação](verification.log) · [Quadro público do problema](https://lefttosolve.com/api/desk/board?problem=SumnerUniversalTournamentConjecture.sumner_conjecture&since=1384443)
