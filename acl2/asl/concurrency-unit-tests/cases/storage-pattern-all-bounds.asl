func main() => integer
begin
    var probe: integer = 3;
    let first = 3;
    let low = 5;
    let high = 7;
    let matches = probe IN {first, low..high};
    assert matches;
    return probe;
end;
