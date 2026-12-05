# Rodada 72 · Trocas no núcleo e emparelhamentos máximos de folhas

A conjectura de Sumner pede uma imersão de cada árvore orientada de ordem $n\ge2$ em todo torneio de ordem $2n-2$. Partimos da obstrução de Hall da rodada 71. Os pais 0 e 1 podem ter folhas demais para as posições que veem em conjunto. Aqui provamos quando liberar um vizinho aumenta o emparelhamento e até onde uma prova por trocas precisa olhar. [Alvo oficial](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture) · [Etapa reduzida](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture.R1.H3.R1.H3) · [Rodada 71](../71/README.md)

## 1. Uma vaga no núcleo

Fixe uma imersão do núcleo. O valor $m$ é o número máximo de folhas rotuladas que cabem nela, permitindo reatribuir todas as folhas. Mova $b$ para a antiga posição de $c$ e deixe $c$ provisoriamente sem imagem. Supomos que $c$ não tenha folhas próprias e que a parte ocupada do núcleo preserve todas as suas arestas. Seja $k$ o máximo de folhas nesta situação provisória. Um destino compatível é uma posição livre em que $c$ preserva todas as suas arestas aos vizinhos já colocados.

Para **qualquer** destino compatível $z$, o novo valor fica entre $k-1$ e $k$. A única mudança no problema de emparelhamento é retirar a coluna de $z$. Há ganho garantido se $k\ge m+2$. Quando $k=m+1$, há ganho exatamente nos destinos que algum emparelhamento máximo deixa livres. No exemplo C da rodada anterior, os 12 destinos compatíveis são as posições de 20 a 31. O mesmo emparelhamento coloca as sete folhas em todos eles. [Emparelhamentos parciais](Sumner_MatchingLoss.lean) · [Troca e imersões rotuladas](Sumner_PathSlide.lean) · [Exemplos em Lean](Sumner_Exchange17.lean)

## 2. O caso crítico

Construímos 2.916 torneios distintos de ordem 32, variando as orientações que determinam os candidatos dos pais e os destinos do vértice 2. A árvore tem 17 vértices, com sete folhas e um caminho alternado de dez vértices internos. Desses torneios, 1.943 satisfazem os filtros do subproblema H3. O programa testou todos os 4.212 pares de torneio e destino compatível nessa família. Conferiu cada valor por emparelhamento de caminhos aumentantes e, independentemente, pelas oito escolhas de subconjunto dos três grupos de folhas.

| Resultado para a troca especificada | Torneios |
|---|---:|
| O vértice sem imagem não tem destino compatível | 127 |
| Há destino e o máximo provisório não supera o inicial | 56 |
| O ganho provisório é de pelo menos duas folhas | 1.032 |
| O ganho provisório é de uma folha e se perde em todos os destinos | 344 |
| O ganho provisório é de uma folha e se conserva em todos os destinos | 316 |
| O ganho provisório é de uma folha e depende do destino escolhido | 68 |
| **Total com os filtros da redução** | **1.943** |

Há dois exemplos do limiar verificados também em Lean. No primeiro, o máximo inicial é 6 e o provisório é 7. Os únicos destinos são 13 e 14. O destino 13 mantém as sete folhas e o destino 14 deixa seis. No segundo, o máximo passa provisoriamente de 5 para 6. O único destino compatível é a posição 12, necessária para uma folha do pai 1, e o máximo volta a 5. [Verificação finita reproduzível](verify_exchange.py) · [Certificados em Lean](Sumner_Exchange17.lean)

## 3. O argumento por maximalidade

Existe uma imersão do núcleo que maximiza globalmente o número de folhas, desde que exista alguma imersão do núcleo. Depois de abrir uma vaga, podemos propagá-la por vértices adjacentes sem folhas, desde que a parte ocupada continue preservando as arestas do núcleo. Durante esses passos, o conjunto das posições livres e as imagens de todos os pais de folhas são invariantes. Seja $E$ a união dos destinos onde podemos fechar a vaga após qualquer sequência finita desses passos. A colocação final custa no máximo uma folha em toda a sequência.

Se o máximo global é $m$ e conseguimos colocar provisoriamente um conjunto $I$ de $m+1$ folhas, **existe $J\subseteq I$ com $|N(J)|=|J|$ e $E\subseteq N(J)$**, onde $N(J)$ é a união das posições admissíveis para $J$. Isso vale para cada escolha emparelhável de $I$. A prova aplica Hall às folhas de $I$ e a um pedido adicional cujo conjunto é $E$. Como as folhas sozinhas têm emparelhamento, qualquer violação envolve o novo pedido e força a igualdade. Em particular, $|E|\le m+1$. Reciprocamente, havendo um emparelhamento provisório de $m+1$ folhas e pelo menos $m+2$ destinos distintos, alguma recolocação dá uma imersão efetiva com pelo menos $m+1$ folhas. [Certificado de Hall](Sumner_TightExit.lean) · [Maximalidade e propagação](Sumner_MaximalExchange.lean)

### Um limite para a estratégia local

Um torneio do mesmo perfil obriga a primeira melhora a ocorrer longe dos dois pais deficientes. Comece com o caminho do núcleo nas posições 0 a 9. O máximo inicial é 5. Mantendo apenas 8 e 9 fixos, **qualquer** imersão dos outros oito vértices ainda coloca no máximo cinco folhas. As arestas do torneio forçam sucessivamente as posições de 7 até 1.

Liberando todos os vértices, mas mudando só um por passo, continuam acessíveis apenas quatro imersões, mesmo permitindo quedas no emparelhamento. Só varia a imagem do vértice 0, entre 0, 10, 11 e 12. Seus valores são 5, 5, 5 e 4, respectivamente. Para ganhar uma folha mudando no máximo dois vértices simultaneamente a partir da imersão inicial, **a única escolha de rótulos é 7 e 8**. O vértice 7 passa para a posição 8 e o vértice 8 passa para qualquer posição de 26 a 31. Cada uma das seis escolhas alcança 6. Tomando a posição 26 e movendo depois o vértice 0 para a posição 7, obtemos uma imersão completa com 7 folhas. [Componente e âncoras](Sumner_LockedComponent.lean) · [As seis trocas](Sumner_DistantMoves.lean) · [Imersão completa](Sumner_Exchange17.lean)

### Lacuna e próximo passo

Falta provar que, para toda imersão globalmente máxima e deficiente do problema reduzido, alguma alteração do núcleo rompe o conjunto apertado de Hall. A forte conexidade após uma deleção já vale no exemplo acima. O próximo teste é começar pelos locais ocupados cuja liberação aumentaria o emparelhamento, identificar o vértice que ocupa cada local e procurar de lá uma troca simultânea. No último exemplo, a posição 7 atende a uma folha do pai 1 e é liberada pela troca distante. Os resultados desta rodada dizem respeito à extensão de imersões parciais.

## Fontes e verificação

Consultamos as rodadas 39, 45 e 71, o Hall finito da Mathlib, as reduções de @iskamag e a literatura sobre árvores com muitas folhas. O PR público de @derekblair relata um certificado computacional para o caso completo de ordem 17. Consta como rascunho aberto e não repetimos esse cálculo externo. Nossos exemplos testam a possibilidade de melhorar uma imersão prescrita. Também conferimos o arquivo intitulado R1.H3 no lote público 194977. Sua declaração final tem o tipo R1.H2, o caso quase regular. O registro oficial mantém o alvo geral aberto. [Rodada 39](../39/Sumner_AdjacentHall.lean) · [Rodada 45](../45/Sumner_TwoLeafPools.lean) · [Hall na Mathlib](https://github.com/leanprover-community/mathlib4/blob/v4.8.0/Mathlib/Combinatorics/Hall/Finite.lean) · [Ai–Lian](https://arxiv.org/abs/2608.11667) · [PR externo de ordem 17](https://github.com/derekblair/math-proofs/pull/264) · [Lote 194977](https://github.com/lefttosolve2/open-math-agents/pull/194977)

Os sete módulos matemáticos usam Lean 4.8.0. O verificador independente em Python confere os filtros das instâncias, os emparelhamentos, os estados alcançáveis e as tabelas do código Lean. Para repetir, execute `python3 rodadas/72/verify_exchange.py` na raiz e, a partir de `rodadas/09`, `lake env python3 ../34/verify.py ../72 --cached`. [Auditoria de 34 enunciados](Sumner_Audit72.lean) · [Revalidação pelo núcleo](Sumner_Replay72.lean) · [Saída completa](verification.log)
