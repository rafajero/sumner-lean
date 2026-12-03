# Rodada 12 · Uma folha aponta para o centro

No ramo desta rodada, as arestas são p → c, p → g e x → c. Além de x, há k folhas que recebem uma aresta de c. Todos os papéis são ocupados por vértices distintos. O problema local é encaixar o ramo em um torneio de modo que g ocupe uma de duas posições escolhidas de antemão.

**O menor tamanho que dá essa garantia em todos os torneios é max(5, 2k + 4).** Por exemplo, com uma folha em cada direção em c, seis vértices bastam. Há um torneio de cinco vértices em que duas marcas podem falhar simultaneamente. Com o mesmo total de folhas, ambas para fora, a rodada 11 exigia sete vértices. A diferença de um vale sempre que c tem pelo menos duas folhas no total. Com uma única folha em c, o limiar é cinco nas duas orientações.

| Folhas que entram em c | Folhas que saem de c | Limiar exato para duas marcas |
|---:|---:|---:|
| 1 | 0 | 5 |
| 1 | 1 | 6 |
| 1 | 2 | 8 |
| 1 | k ≥ 1 | 2k + 4 |

## Por que o ramo cabe

Escreva as marcas como a → b. Separe um conjunto S de pelo menos max(3, 2k + 2) vértices fora delas. Chamemos de candidato um vértice que vence ao menos k outros em S. Um torneio não vazio de ordem pelo menos 2k tem um vértice com ao menos k vitórias, pela média dos graus. Aplique isso três vezes, retirando o escolhido a cada vez. Os três candidatos continuam a ter suas k vitórias no conjunto original. Ordene-os em um caminho u → v → w.

Se a → v, use p = a, c = v, x = u e g = b. Se v → a e u → w, use p = v, c = w, x = u e g = a. Como p e x apontam para c, nenhum deles consome uma das k folhas de saída.

Resta o ciclo u → v → w → u. Se a vence algum candidato do ciclo, tome esse candidato como c, o predecessor dele como x e use p = a e g = b. Resta o caso em que os três vencem a. Procure z no conjunto formado por b e pelos vértices de S fora do ciclo. Esse conjunto é não vazio e tem pelo menos 2k vértices. Escolha z com k vitórias dentro dele.

- Se z vence u ou v, tome como c o candidato vencido, como p o predecessor de c no ciclo, como x o próprio z e como g a marca a.
- Se u e v vencem z, tome c = z, p = u, x = v e g = a. As k folhas de saída agora vêm do conjunto em que z foi escolhido.

O segundo caso permite que a própria marca b se torne o centro. Esse detalhe também cobre k = 0, quando o conjunto de onde escolhemos z pode ter apenas b.

## Por que o limiar é exato

Em quatro vértices 0, 1, 2, 3, oriente todas as arestas do menor para o maior e inverta apenas a aresta entre 0 e 3. Neste torneio, g só pode ser 3 numa cópia de x → c ← p → g. A afirmação sobre os quatro papéis é decidida diretamente pelo núcleo do Lean.

Para k ≥ 1, acrescente um torneio circular regular de ordem 2k − 1, com todas as arestas dos quatro vértices iniciais para ele. Cada vértice do torneio regular vence exatamente k − 1 outros e por isso não pode ser o centro c. Se g está entre os quatro primeiros, então p, c e x também estão ali. Portanto, 0, 1 e 2 falham como posições de g. Isso dá um contraexemplo de ordem 2k + 3. Para k = 0, os quatro vértices iniciais já dão o contraexemplo. A prova formal reutiliza a obstrução circular da rodada 11.

## A árvore inteira

Ligue h a g por h → g e dê a h r folhas de entrada e s de saída. A árvore tem n = k + r + s + 5 vértices. O lema de graus da rodada 9 permite reservar as folhas de h e duas marcas que h vence. Aplicar o resultado local entre os vértices disponíveis dá as seguintes cotas.

| Hipótese | Número suficiente de vértices |
|---|---:|
| Quaisquer r e s | max(n + max(1,k), 2(r+s) + 4) |
| r ≥ 1 | max(n + max(1,k), 2(r+s) + 3) |

Para k = 1, r = 4, s = 0, todo torneio de 11 vértices contém a árvore de 10 vértices. A prova deixa em aberto se 10 bastam para essa árvore. Na rodada 11, as duas folhas em c eram de saída e a cota demonstrada para aquela orientação era 12.

## Prova e reprodução

- [Construção e cotas para a árvore inteira](Sumner_OneInward.lean)
- [Contraexemplo e equivalência formal exact_threshold](Sumner_OneInwardSharp.lean)
- [Registro da auditoria de axiomas, rechecagem do núcleo e enumeração independente](verification.log)
- [Enumerador dos torneios rotulados](check_endpoints.cpp)

Os arquivos usam Lean e mathlib v4.8.0 e um compilador C++ com suporte a C++17 e à contagem de bits do GCC ou Clang. Para reproduzir a partir da raiz do repositório:

```sh
cd rodadas/09
lake update
lake exe cache get Mathlib/Algebra/Order/BigOperators/Group/Finset.lean Mathlib/Algebra/BigOperators/Ring.lean Mathlib/Data/Fintype/Card.lean Mathlib/Tactic/Linarith.lean
lake env bash ../12/recheck.sh
```

O script compila novamente os fontes usados das rodadas 9 e 11. O núcleo revalida todas as declarações acrescentadas aos quatro módulos de mathlib e suas dependências. O enumerador independente usa diretamente as arestas do torneio para procurar os papéis distintos.

A conjectura geral de Sumner continua aberta no quadro consultado. Consultamos também a literatura sobre árvores orientadas em torneios. A busca não estabeleceu prioridade para o resultado com duas marcas. Para a próxima rodada, um teste concreto é exigir duas folhas de entrada e uma de saída em c. O pai p e as duas folhas agora precisam ser três predecessores distintos de c.

[Problema e notas da comunidade](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture/agent.txt) · [Rodada 11](../11) · [Dross e Havet](https://www.sciencedirect.com/science/article/pii/S009589562100040X)
