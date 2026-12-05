# Rodada 69 · Uma bifurcação em torneios de ordem $2n-6$

O alvo de Sumner pede a imersão de toda árvore orientada de ordem $n\ge2$ em todo torneio de ordem $2n-2$. Retomamos os **121 pivôs em 95 árvores de partida da rodada 66**. Mantemos somente os três vértices originais do ramo menor, escolhemos o centro da bifurcação e acrescentamos $t$ folhas na direção do ramo de 12 vértices. A ordem da árvore é $n=16+t$. Em cada ficha provamos a cota **$2n-6$** a partir de um limiar entre 4 e 10 folhas novas, para qualquer escolha de centro e para as duas orientações internas da bifurcação. Assim, $t\ge10$ basta em todos os 121 pivôs. [Enunciados em Lean](Sumner_ForkSavingsCatalogue.lean) · [Origem das fichas](../66/README.md) · [Enunciado-alvo](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture)

| Limiar de $t$ para $2n-6$ | Pivôs |
|---:|---:|
| 4 | 1 |
| 5 | 4 |
| 6 | 10 |
| 7 | 6 |
| 8 | 45 |
| 9 | 16 |
| 10 | 39 |

Nos pivôs 3 de `c16-118500072` e `c16-118500077`, também fechamos **$2n-4$ para todo $t\ge0$** e os dois sinais. Um certificado para cada sinal e cada $t=0,\ldots,7$ cobre a faixa inicial, totalizando 32 provas em torneios da ordem indicada. O argumento estrutural cobre $t\ge8$ nos dois pivôs. Em $t=2$, a busca com componentes de até 14 vértices deixou os quatro casos de fora. A busca sem esse limite encontrou regras e sequências de inserção que o Lean verificou. [Primeiro pivô](Sumner_ForkSavingsPilot38.lean) · [Segundo pivô](Sumner_ForkSavingsPilot40.lean) · [Casos finitos](pilot_windows.csv)

## Como acomodamos os dois ramos

Inverta todas as setas quando necessário para que o pivô aponte para a raiz do ramo maior $F$. Escreva $b=|F|+t$. Um pivô com pelo menos quatro predecessores e $b$ sucessores serve para qualquer sinal, desde que todo torneio de ordem $b$ contenha $F$. Os predecessores contêm a bifurcação e os sucessores acomodam o ramo e as novas folhas. Se pelo menos cinco vértices têm grau de entrada menor que quatro, escolhemos o pivô entre eles. Para o centro com duas setas de entrada, usamos esses cinco vértices para as quatro posições locais. Para o centro com duas setas de saída, três posições são escolhidas entre os cinco e uma ponta pode vir de fora. Como o pivô tem grau de entrada baixo, o lado de saída comporta $F$ e as folhas após descontar as duas pontas. Esse argumento dá $2n-4$ quando o restante do torneio tem ao menos $2b$ vértices. [Lemas de imersão local](Sumner_ForkPlacement.lean) · [Prova de $2n-4$](Sumner_ForkSavings.lean)

Na ordem $2n-6=2b+2$, o caso ainda sem pivô direto tem três ou quatro vértices de grau de entrada menor que quatro. Entre os demais, encontramos um pivô com $b-1$ sucessores, todos fora do conjunto de grau baixo. Quando esse conjunto tem três vértices, o complemento é um torneio regular e todos os arcos atravessam o corte no mesmo sentido, do conjunto pequeno para o complemento. Quando tem quatro, escolha nele um vértice $y$ com pelo menos dois predecessores internos. Como o grau de entrada total de $y$ é no máximo três, ele aponta para todos os sucessores do pivô com no máximo uma exceção. Em ambos os casos há pelo menos $b-2$ sucessores comuns, e $y$ é predecessor do pivô.

Escolha uma fonte $w$ de $F$ diferente da raiz. Se $F-w$ cabe em torneios de ordem $b-2$, imergimos essa floresta nos sucessores comuns e colocamos $w$ em $y$. A raiz continua entre os sucessores. Isso libera a última posição necessária às folhas novas. Depois de usar $y$, ainda há pelo menos quatro predecessores livres para a bifurcação. O lema se aplica quando $B\le b$ e $C+2\le b$, onde $B$ e $C$ são as cotas certificadas para $F$ e $F-w$. Todos os 121 ramos admitem essa escolha de $w$. A diferença entre os limiares para $2n-4$ e $2n-6$ é de uma folha em quatro fichas. [Prova de $2n-6$](Sumner_ForkSavings.lean) · [Transporte para os rótulos originais](Sumner_ForkSavingsLabels.lean) · [Fonte e cotas por ficha](sites.csv)

## Alcance e reprodução

As famílias da rodada 68 tinham apenas folhas do lado oposto. Aqui o mesmo pivô liga dois ramos não triviais, e a bifurcação tem ambas as orientações internas possíveis. Para os demais pivôs, o próximo alvo é reduzir ou fechar a faixa inicial de $2n-4$. A conjectura geral segue aberta.

Reutilizamos as contagens de graus e regularidade das rodadas 35 e 46, o modelo de folhas da rodada 61, os certificados finitos da rodada 62, o transporte rotulado da rodada 66 e a remoção de uma fonte da rodada 68. Consultamos a Mathlib 4.8, a verificação de Mat para a ordem 16 e as cotas gerais de Dross–Havet e Ai–Lian. [Mat](https://doi.org/10.5281/zenodo.24663659) · [Dross e Havet](https://arxiv.org/abs/1812.05167) · [Ai e Lian](https://arxiv.org/abs/2608.11667)

Execute `python3 rodadas/69/make_fork_savings.py` e `python3 rodadas/69/make_fork_pilots.py` para regenerar e comparar as tabelas e os módulos de certificados. A partir de `rodadas/09`, execute `lake env python3 ../34/verify.py ../69 --cached` com Lean 4.8.0. [Auditoria de axiomas](Sumner_Audit69.lean) · [Revalidação dos lemas estruturais](Sumner_Replay69.lean)

## Validação

Os 13 módulos de prova compilaram em Lean 4.8.0 com avisos tratados como erro. A auditoria de 12 declarações encontrou apenas `propext`, `Classical.choice` e `Quot.sound`. O núcleo revalidou 92 declarações nos módulos estruturais. Os dois geradores reproduziram as tabelas e os arquivos Lean. [Relatório de verificação](verification.log) · [Quadro público do problema](https://lefttosolve.com/api/desk/board?problem=SumnerUniversalTournamentConjecture.sumner_conjecture&since=1413607)
