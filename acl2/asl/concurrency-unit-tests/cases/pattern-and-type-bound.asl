func main() => integer
begin
    let low = 2;
    let high = 6;
    var value: integer = 4;
    let bounded = value as integer{low..high};
    let selected = bounded IN {low..high};
    return if selected then bounded else 0;
end;
