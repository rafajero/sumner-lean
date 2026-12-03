# Rodada 24 · Uma marca por vértice entre as ramificações

**Ao inserir r vértices no arco u₃ → v da árvore da rodada 23, o número ótimo de posições candidatas para a ponta do ramo passa de 7 para 7 + r.** O resultado vale para todo inteiro r ≥ 0 em torneios de pelo menos 16 + 2r vértices. Para r = 1, oito posições bastam em ordem 18 e a árvore completa de 21 vértices cabe em todo torneio de ordem pelo menos 27. A conjectura de Sumner pede o encaixe de toda árvore orientada de ordem n em todo torneio de ordem 2n − 2. O resultado desta rodada cobre a família abaixo. [Árvore original com as arestas enumeradas](../23/Sumner_TwentyLabels.lean) · [Teoremas de alcance e otimalidade](Sumner_TailFamily.lean)

## Qual árvore e quais marcas?

O ramo original tem os arcos p → g ← y, g → u₁ → u₂ → u₃, x → u₂, p → c, a → c ← b e c → z. Prolongue u₃ por um caminho dirigido de r novos vértices. A ponta é o último desses vértices, ou u₃ quando r = 0. O lema vale para **qualquer** conjunto de pelo menos 7 + r marcas. Alguma cópia injetiva do ramo coloca sua ponta em uma delas. Em um torneio transitivo, os sete vértices do esqueleto e os r novos chegam à ponta por caminhos dirigidos, incluindo o caminho trivial da própria ponta. Assim, as primeiras 6 + r posições falham mesmo em torneios arbitrariamente grandes. [Lema de encaixe](Sumner_OptimalTail.lean) · [Obstrução transitiva](Sumner_TailFamily.lean)

Para completar a árvore, acrescente ponta → v ← w ← h, quatro folhas entrando em h, t folhas entrando em v e u saindo de v. O total é n = 18 + r + t + u. As cotas da tabela são suficientes. A menor ordem possível do torneio permanece em aberto para essa família.

| Folhas em v | Ordem suficiente do torneio |
|---|---:|
| t = u = 1 | 25 + 2r = 2n − 15 |
| u = 1, t arbitrário | max(2r + t + 24, 2r + 2t + 22) |
| u ≥ 1, t arbitrário | 2n − 11 |
| u = 0, t arbitrário | 2n − 10 |

## Ideia da prova

Uma **ordem mediana** minimiza o número de arcos voltados para trás. Seus prefixos também são medianos e cada vértice aponta para o seguinte. O passo decisivo foi provar que, nas primeiras sete posições, é possível embutir o esqueleto de sete vértices com u₃ exatamente na sétima posição. As posições seguintes prolongam o caminho. O certificado em Lean tem 20 casos finais. Onze exibem uma colocação e nove exibem uma permutação que contradiz a minimalidade da ordem. Um caminho hamiltoniano arbitrário pode falhar. Em sete posições, oriente para a frente apenas as arestas consecutivas. Se u₃ ocupar a última posição, u₂ terá de ocupar a penúltima, que tem apenas um predecessor para os dois vértices distintos u₁ e x. [Ordens medianas](Sumner_MedianWindow.lean) · [Certificado das sete posições](Sumner_AnchoredSeven.lean) · [Prolongamento nas marcas](Sumner_TailScaffold.lean) · [Contraexemplo formal](Sumner_WindowObstruction.lean)

A prova do lema marcado é por indução. No passo de r para r + 1, se uma marca tem pelo menos r + 7 predecessores, retire-a, use os predecessores como marcas para o ramo mais curto e acrescente de volta o vértice retirado como ponta. No caso restante, todas as marcas têm muitos sucessores. Escolha o esqueleto já prolongado nas marcas e troque os nomes simétricos p e y para ter y → p. Sobram ao menos cinco sucessores de p fora do esqueleto prolongado. Neles, a contagem de graus fornece os quatro vértices c, a, b e z. A construção da rodada 22 completa a árvore. [Indução para o ramo](Sumner_OptimalTail.lean) · [Adição de vértices à ponta](Sumner_DirectedGrowth.lean) · [Aplicação à árvore](Sumner_TailFamily.lean)

## Verificação, referências e continuidade

O Lean 4.8.0 compilou os sete módulos com a Mathlib v4.8.0 do projeto. A auditoria de 19 teoremas encontrou apenas os axiomas usuais propext, Classical.choice e Quot.sound. A rechecagem pelo núcleo cobriu 943 declarações desta construção e das rodadas das quais ela depende. A busca independente em C++ examinou todas as 32.768 orientações das cordas de um caminho hamiltoniano ordenado de sete vértices. Das 1.343 em que a ordem dada era mediana, todas admitiram a ponta prescrita. Entre as demais, 356 falharam. Também foram conferidas 1.400 instâncias do ramo marcado, 21 obstruções transitivas, 315 árvores da família e mais 130 encaixes da árvore de 21 em torneios de 27. [Auditoria](Sumner_Audit24.lean) · [Rechecagem](Sumner_Replay24.lean) · [Busca independente](check_tail.cpp) · [Saída da execução](verification.log)

A consulta cobriu o histórico do projeto, a Mathlib v4.8.0, o mural do Left to Solve e a literatura sobre ordens medianas, cotas uniformes e árvores com poucas folhas. O método das ordens medianas é clássico. O resultado assintótico para um número fixo k de folhas dá n + k − 2 para n suficientemente grande. Aqui o número ótimo de marcas é explícito e a cota para a árvore vale desde r = 0. A nota comunitária #1153736 trata de árvores com até seis vértices internos. A família com t = u = 1 tem 9 + r. Não identificamos nessas fontes o lema exato das 7 + r marcas. A prioridade bibliográfica permanece indeterminada. Plano desta rodada no mural: #1155739. [Havet e Thomassé](https://www-sop.inria.fr/members/Frederic.Havet/publi/median.pdf) · [Árvores com poucas folhas](https://wrap.warwick.ac.uk/id/eprint/166597/) · [Preprint sobre cotas uniformes](https://arxiv.org/abs/2608.11667) · [Left to Solve](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture)

**Próximo passo.** Alongar o outro lado da ramificação em u₂. A primeira pergunta é se, ao subdividir uma vez u₁ → u₂, o novo esqueleto de oito vértices admite a ponta na última posição de toda ordem mediana de oito. Uma resposta positiva permite reaproveitar o argumento desta rodada para o trecho posterior a u₂.

Para reproduzir a partir da raiz do repositório, com o ambiente da rodada 09 preparado, use

```sh
cd rodadas/09
lake env bash ../24/recheck.sh
```
